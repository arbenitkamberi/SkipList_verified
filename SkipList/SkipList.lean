import Velvet.Std
import CaseStudies.TestingUtil

set_option loom.semantics.termination "partial"
set_option loom.semantics.choice "demonic"

namespace SkipListVelvet

-- POSSIBLE IMPROVEMENTS:
-- Reachability: All nodes reachable from an upper layer must also be reachable from the layer below.

-- DEFINITIONS
def MAX_LEVEL : Nat := 16 -- can be changed to any positive value

@[ext] structure Node where
  value : Int
  forward : Array (Option Nat)
deriving Inhabited, Repr, BEq

@[ext] structure SkipList where
  head    : Nat -- sentinal node, never changes, forward pointers are updated to point to the first node at each level
  maxLevel: Nat
  nodes   : Array Node
deriving Inhabited, Repr, BEq




-- PROPERTIES and INVARIANTS
@[grind]
def nodeAndHeadProps (n : Node) (head : Nat) (maxLevel : Nat) (nodes : Array Node) :=
  n.forward.size = maxLevel
  -- Nodes can only point to other nodes and no node points to head
  ∧ (∀ i : Nat, i < n.forward.size → n.forward[i]!.isSome → n.forward[i]!.get! < nodes.size ∧ n.forward[i]!.get! ≠ head)
  -- The next two properties require reachability to prove that they are maintained by insert.
  -- No gaps in forward pointers
  --∧ (∀ i : Nat, i + 1 < n.forward.size → n.forward[i].isNone → n.forward[i+1].isNone)
  -- Forward pointers point to nodes in increasing order
  --∧ (∀ i : Nat, i + 1 < n.forward.size → n.forward[i]!.isSome → n.forward[i+1]!.isSome → n.forward[i]!.get! < nodes.size ∧ n.forward[i+1]!.get! < nodes.size ∧ nodes[n.forward[i]!.get!]!.value ≤ nodes[n.forward[i+1]!.get!]!.value)

@[grind]
def nodeProps (n : Node) (head : Nat) (maxLevel : Nat) (nodes : Array Node) :=
  -- Forward pointers point to nodes with greater value
  (∀ i : Nat, i < n.forward.size → n.forward[i]!.isSome → nodes[n.forward[i]!.get!]!.value > n.value)
  ∧ nodeAndHeadProps n head maxLevel nodes

@[grind]
def headProps (head : Nat) (maxLevel : Nat) (nodes : Array Node) :=
  head = 0 ∧ nodes[head]!.value = 0
  ∧ nodeAndHeadProps nodes[head]! head maxLevel nodes

@[grind]
def skipListProps (head : Nat) (maxLevel : Nat) (nodes : Array Node) :=
  maxLevel > 0 ∧ nodes.size > 0
  -- Props that hold for all nodes including head
  ∧ (∀ i : Nat, i < nodes.size → nodeAndHeadProps (nodes[i]!) head maxLevel nodes)
  -- nodeProps holds for all nodes except head
  ∧ (∀ i : Nat, i < nodes.size ∧ i ≠ head → nodeProps (nodes[i]!) head maxLevel nodes)
  -- headProps holds for head only
  ∧ headProps head maxLevel nodes




-- LEMMAS for grind
-- general lemmas
attribute [grind]
  Array.size_push
  Array.getElem_push_lt
  Array.getElem_push_eq
  Array.getElem_set_ne
  Array.getElem_set_self
  Option.isSome_some
  Option.some_get!
  Option.not_isNone
  Option.not_isSome
  Option.isNone_none
  Option.eq_none_of_isNone
  Prod.mk_inj
  SkipListVelvet.Node.ext
  SkipListVelvet.SkipList.ext

@[grind]
lemma Array.size_set! (a : Array α) (i : Nat) (v : α) :
  (a.set! i v).size = a.size := by
  simp
@[grind]
lemma forall_replicate_none (a : Array (Option Nat)) (lvl : Nat ) :
  a = Array.replicate lvl none → ∀ i : Nat, i < a.size → ¬(a[i]!.isSome) :=
  by
    grind
@[grind]
lemma set_other (nodes : Array Node) (i j : Nat) (v : Node) :
  i ≠ j → j < nodes.size → (nodes.set! i v)[j]! = nodes[j]! := by
  grind

-- properties and their preservation
@[grind]
lemma non_self_referal (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  skipListProps head maxLevel nodes
  → ∀ k i : Nat, k < nodes.size → i < maxLevel → nodes[k]!.forward[i]!.isSome → nodes[k]!.forward[i]!.get! ≠ k := by
  grind
@[grind]
lemma nodeProps_push (n : Node) (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  nodeProps n head maxLevel nodes → nodeProps n head maxLevel (nodes.push n) := by
  simp [nodeProps]
  intro h1 h2
  and_intros <;> try grind
@[grind]
lemma nodeProps_push2 (n : Node) (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  skipListProps head maxLevel nodes
  → nodeProps n head maxLevel (nodes.push n)
  → ∀ i : Nat, i < nodes.size ∧ i ≠ head → nodeProps (nodes[i]!) head maxLevel (nodes.push n) := by
  intro h1 h2 i hi
  and_intros <;> try grind
@[grind]
lemma headProps_push (n : Node) (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  maxLevel > 0 → nodes.size > 0
  → headProps head maxLevel nodes
  → nodeProps n head maxLevel (nodes.push n)
  → headProps head maxLevel (nodes.push n) := by
  intro h1 h2 h3 h4
  simp [headProps]
  and_intros <;> try grind
@[grind]
lemma addNodeSkipListProps (sl : SkipList) (n : Node) :
  skipListProps sl.head sl.maxLevel sl.nodes
  → nodeProps n sl.head sl.maxLevel sl.nodes
  → skipListProps sl.head sl.maxLevel (sl.nodes.push n) :=
by
  intro h1 h2
  have h3 : nodeProps n sl.head sl.maxLevel (sl.nodes.push n) := nodeProps_push n sl.head sl.maxLevel sl.nodes h2
  simp [skipListProps]
  and_intros <;> try grind
@[grind]
lemma new_node (value : Int) (head : Nat) (maxLevel : Nat) (nodes : Array Node)  :
  skipListProps head maxLevel nodes
  → nodeProps { value := value, forward := Array.replicate maxLevel none } head maxLevel nodes := by
  intro h1
  simp [nodeProps]
  and_intros <;> try grind
@[grind]
lemma forward_size (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  skipListProps head maxLevel nodes
  → ∀ i : Nat, i < nodes.size → nodes[i]!.forward.size = maxLevel := by
  grind
@[grind]
lemma forward_nodes (head : Nat) (maxLevel : Nat) (nodes : Array Node) :
  skipListProps head maxLevel nodes
  → (∀ i j : Nat, i < nodes.size → j < maxLevel →
  nodes[i]!.forward[j]!.isSome →
  nodes[i]!.forward[j]!.get! < nodes.size ∧ nodes[i]!.forward[j]!.get! ≠ head) := by
  grind
@[grind]
lemma insert_node_eq (head : Nat) (maxLevel : Nat) (nodes : Array Node) (newNode : Node) :
  let newNodes := nodes.push newNode
  skipListProps head maxLevel nodes
  → skipListProps head maxLevel (nodes.push newNode)
  → ∀ i : Nat, i < nodes.size → newNodes[i]! = nodes[i]! := by
  grind
@[grind]
lemma insert_node_forward_eq (head : Nat) (maxLevel : Nat) (nodes : Array Node) (newNode : Node) :
  let newNodes := nodes.push newNode
  skipListProps head maxLevel nodes
  → skipListProps head maxLevel (nodes.push newNode)
  → ∀ i j : Nat,  i < nodes.size → j < maxLevel → newNodes[i]!.forward[j]!.isSome → newNodes[newNodes[i]!.forward[j]!.get!]! = nodes[nodes[i]!.forward[j]!.get!]! := by
  grind

-- aliasing / modification of nodes inside the array (! grind struggles here)
@[grind]
lemma set_forward_size (nodes : Array Node) (idx : Nat) (newFwd : Array (Option Nat)) (k : Nat)
    (hk : k < nodes.size) (hfwd : newFwd.size = (nodes[idx]!.forward).size) :
    (nodes.set! idx { value := nodes[idx]!.value, forward := newFwd })[k]!.forward.size =
    nodes[k]!.forward.size := by
  by_cases h : k = idx <;> grind
@[grind]
lemma set_forward_get (nodes : Array Node) (idx : Nat) (newFwd : Array (Option Nat)) (k i : Nat)
    (hk : k < nodes.size) (hi : i < newFwd.size) (hfwd : newFwd.size = nodes[idx]!.forward.size) :
    (nodes.set! idx { value := nodes[idx]!.value, forward := newFwd })[k]!.forward[i]! =
    if k = idx then newFwd[i]! else nodes[k]!.forward[i]! := by
  by_cases h : k = idx <;> grind
@[grind]
lemma set_value_get (nodes : Array Node) (idx : Nat) (newFwd : Array (Option Nat)) (k : Nat)
    (hk : k < nodes.size) :
    (nodes.set! idx { value := nodes[idx]!.value, forward := newFwd })[k]!.value =
    nodes[k]!.value := by
  by_cases h : k = idx <;> grind




-- METHODS
-- Empty skip list
method mkSkipList (maxLevel : Nat) return (sl : SkipList)
  require maxLevel > 0
  ensures skipListProps sl.head sl.maxLevel sl.nodes
  do
    return { head := 0, maxLevel := maxLevel, nodes := #[{value := 0, forward := Array.replicate maxLevel none}] }

prove_correct mkSkipList by
  loom_solve


-- helpers
method mkNode (value : Int) (sl : SkipList) return (n : Node)
  require skipListProps sl.head sl.maxLevel sl.nodes
  ensures n.value = value
  ensures n.forward.size = sl.maxLevel
  ensures ∀ i : Nat, i < sl.maxLevel → ¬(n.forward[i]!.isSome)
  ensures ∀ i : Nat, i < sl.maxLevel → n.forward[i]! = none
  ensures nodeProps n sl.head sl.maxLevel sl.nodes
  ensures nodeProps n sl.head sl.maxLevel (sl.nodes.push n)
  do
    return { value := value, forward := Array.replicate sl.maxLevel none }

prove_correct mkNode by
  loom_solve

method randomLevel (maxLevel : Nat) return (lvl : Nat)
  require 1 ≤ maxLevel
  ensures 1 ≤ lvl ∧ lvl ≤ maxLevel
  do
    let r :| r ≥ 1 ∧ r ≤ maxLevel
    return r

prove_correct randomLevel by
  loom_solve




-- =================== search ===================
method search_internal (sl : SkipList) (lvl : Nat) (x : Int) return (result : Prod (Option Nat) (Array (Option Nat)))
  require skipListProps sl.head sl.maxLevel sl.nodes
  require 1 ≤ lvl ∧ lvl ≤ sl.maxLevel

  -- update array containing only head or nodes with value < x that point to nodes with value ≥/> x
  ensures ∀ j, j < lvl → sl.nodes[result.2[j]!.get!]!.forward[j]!.isSome → sl.nodes[sl.nodes[result.2[j]!.get!]!.forward[j]!.get!]!.value ≥ x
  ensures result.1 = none → ∀ j, j < lvl → sl.nodes[result.2[j]!.get!]!.forward[j]!.isSome → sl.nodes[sl.nodes[result.2[j]!.get!]!.forward[j]!.get!]!.value > x
  ensures ∀ j, j < lvl → result.2[j]!.get! ≠ sl.head → sl.nodes[result.2[j]!.get!]!.value < x

  -- found node with value x or none if it doesn't exist
  ensures result.1.isSome → result.1.get! ≠ sl.head
  ensures result.1.isSome → result.1.get! < sl.nodes.size
  ensures result.1.isSome → sl.nodes[result.1.get!]!.value = x
  ensures result.1.isSome → nodeProps (sl.nodes[result.1.get!]!) sl.head sl.maxLevel sl.nodes

  -- update array is filled with valid indices of nodes in the skip list (including head) and has no gaps
  ensures ∀ j, j < lvl → result.2[j]!.isSome
  ensures ∀ j, j < lvl → result.2[j]!.get! < sl.nodes.size

  -- sizes and indices
  ensures result.2.size = lvl
  ensures 1 ≤ result.2.size ∧ result.2.size ≤ sl.maxLevel
  do
    let mut head := sl.head
    let nodes := sl.nodes
    let mut update : Array (Option Nat) := Array.replicate lvl none
    let mut found := none

    let mut curr := some head
    let mut i := lvl
    while i > 0
      -- invariants: current node properties
      invariant curr.isSome
      invariant curr.get! ≠ head → nodeProps (nodes[curr.get!]!) head sl.maxLevel nodes
      invariant curr.get! ≠ head → sl.nodes[curr.get!]!.value < x
      invariant curr.get! < nodes.size
      invariant nodeAndHeadProps (nodes[curr.get!]!) head sl.maxLevel nodes
      invariant nodes[curr.get!]!.forward.size = sl.maxLevel

      -- invariant: skip list properties hold
      invariant skipListProps head sl.maxLevel nodes

      -- invariants: sizes and indices
      invariant i ≤ sl.maxLevel
      invariant i - 1 < update.size
      invariant lvl = update.size
      invariant i ≤ lvl
      invariant head < nodes.size

      -- invariant: found property
      invariant found.isSome → nodes[found.get!]!.value = x
      invariant found.isSome → found.get! < sl.nodes.size ∧ found.get! ≠ sl.head

      -- invariants: update array pointing to valid nodes (including head)
      invariant ∀ j, j < lvl → update[j]!.isSome → update[j]!.get! < nodes.size

      --invariants: nodes in the update array only point to nodes with value ≥/> than x or are none
      -- NOTE: head can also point to a node with a negative number
      invariant ∀ j, j < lvl → update[j]!.isSome → nodes[update[j]!.get!]!.forward[j]!.isSome → nodes[nodes[update[j]!.get!]!.forward[j]!.get!]!.value ≥ x
      invariant found = none → ∀ j, j < lvl → update[j]!.isSome → nodes[update[j]!.get!]!.forward[j]!.isSome → nodes[nodes[update[j]!.get!]!.forward[j]!.get!]!.value > x
      invariant ∀ j, j < lvl → update[j]!.isSome → update[j]!.get! ≠ head → nodes[update[j]!.get!]!.value < x

      -- invariants: update array has no gaps
      invariant ∀ j, j ≥ i → j < lvl → update[j]!.isSome
      done_with ∀ j, j < lvl → update[j]!.isSome

      do
        let mut canMoveForward : Bool := true
        while canMoveForward = true
          -- invariants: current node properties
          invariant curr.isSome
          invariant curr.get! ≠ head → nodeProps (nodes[curr.get!]!) head sl.maxLevel nodes
          invariant curr.get! ≠ head → sl.nodes[curr.get!]!.value < x
          invariant curr.get! < nodes.size
          invariant nodeAndHeadProps (nodes[curr.get!]!) head sl.maxLevel nodes
          invariant nodes[curr.get!]!.forward.size = sl.maxLevel

          -- invariants: sizes and indices
          invariant i ≤ sl.maxLevel
          invariant i - 1 < update.size
          invariant lvl = update.size
          invariant i ≤ lvl
          invariant head < nodes.size

          -- invariant: found property
          invariant found.isSome → nodes[found.get!]!.value = x
          invariant found.isSome → found.get! < sl.nodes.size ∧ found.get! ≠ sl.head

          -- invariants: update array pointing to valid nodes (including head)
          invariant update[i - 1]!.isSome → update[i - 1]!.get! < nodes.size
          invariant ∀ j, j < lvl → j ≠ i - 1 → update[j]!.isSome → update[j]!.get! < nodes.size

          --invariants: nodes in the update array only point to nodes with value ≥/> than x or are none
          invariant ∀ j, j < lvl → update[j]!.isSome → nodes[update[j]!.get!]!.forward[j]!.isSome → nodes[nodes[update[j]!.get!]!.forward[j]!.get!]!.value ≥ x
          invariant found = none → ∀ j, j < lvl → update[j]!.isSome → nodes[update[j]!.get!]!.forward[j]!.isSome → nodes[nodes[update[j]!.get!]!.forward[j]!.get!]!.value > x
          invariant ∀ j, j < lvl → update[j]!.isSome → update[j]!.get! ≠ head → nodes[update[j]!.get!]!.value < x

          -- invariants: update array has no gaps
          invariant ∀ j, j > i - 1 → j < lvl → update[j]!.isSome
          invariant canMoveForward = false → update[i - 1]!.isSome
          done_with update[i - 1]!.isSome ∧ ∀ j, j ≥ i - 1 → j < lvl → update[j]!.isSome

          do
            let idx := curr.get!
            let node := nodes[idx]!
            if node.forward[i - 1]!.isSome ∧ nodes[node.forward[i - 1]!.get!]!.value < x then
              if node.forward[i - 1]!.get! < nodes.size then -- This if exists only to assist loom_solve, it would already fail before getting here without this condition holding
                curr := node.forward[i - 1]!
            else
              if node.forward[i - 1]!.isSome ∧ nodes[node.forward[i - 1]!.get!]!.value = x then
                if node.forward[i - 1]!.get! < nodes.size then -- This if exists only to assist loom_solve, it would already fail before getting here without this condition holding
                  found := some node.forward[i - 1]!.get! -- value already exists
              update := update.set! (i - 1) curr
              canMoveForward := false
        i := i - 1

    return (found, update)

set_option maxHeartbeats 4000000 in
prove_correct search_internal by
  loom_solve



method search (sl : SkipList) (x : Int) return (result : Option Nat)
  require skipListProps sl.head sl.maxLevel sl.nodes
  ensures result.isSome → result.get! ≠ sl.head
  ensures result.isSome → result.get! < sl.nodes.size
  ensures result.isSome → sl.nodes[result.get!]!.value = x
  ensures result.isSome → nodeProps (sl.nodes[result.get!]!) sl.head sl.maxLevel sl.nodes
  do
    let (found, update) ← search_internal sl sl.maxLevel x
    return found

prove_correct search by
  loom_solve




-- =================== delete ===================
@[grind]
lemma delete_internal_skipListProps
(head : Nat) (maxLevel : ℕ)
(nodes : Array Node)
(updateNodeIdx found lvl : ℕ)
(require_1 : lvl < maxLevel)
(require_2 : found < nodes.size)
(require_3 : found ≠ head)
(require_4 : updateNodeIdx ≠ head → ∀ k < maxLevel, nodes[updateNodeIdx]!.value < nodes[found]!.value)
(require_5 : updateNodeIdx < nodes.size)
(require_6 : skipListProps head maxLevel nodes) :
 skipListProps head maxLevel
  (nodes.set! updateNodeIdx
    { value := nodes[updateNodeIdx]!.value,
      forward := nodes[updateNodeIdx]!.forward.set! lvl nodes[found]!.forward[lvl]! }) := by
  unfold skipListProps
  and_intros
  { grind }
  { grind }
  {
    intro i hi
    unfold nodeAndHeadProps
    and_intros
    {grind}
    {
      intro k hkSize hkForwardSome
      and_intros <;> by_cases h1 : updateNodeIdx = i <;> grind
    }
  }
  {
    intro i hi
    unfold nodeProps
    and_intros
    {
      intro k hkSize hkForwardSome
      by_cases h1 : updateNodeIdx = i
      {
        by_cases h2: lvl = k
        {
          simp_all
          grind
        }
        { grind }
      }
      { grind }
    }
    { grind }
    {
      intro k hkSize hkForwardSome
      and_intros <;> by_cases h1 : updateNodeIdx = i <;> grind
    }
  }
  { grind }
  { grind }
  { grind }
  { grind }

-- Performs the delete on a given level, given the predecessor of the node to be deleted
method delete_internal (head : Nat) (maxLevel : Nat) (nodes : Array Node) (updateNodeIdx : Nat) (found : Nat) (lvl : Nat) return (res : Array Node)
  require skipListProps head maxLevel nodes
  require lvl < maxLevel

  -- predecessor node properties
  require updateNodeIdx < nodes.size
  require updateNodeIdx ≠ head → (∀ k : Nat, k < maxLevel → nodes[updateNodeIdx]!.value < nodes[found]!.value)
  -- node to be deleted properties

  require found ≠ head
  require found < nodes.size

  ensures res.size = nodes.size
  ensures skipListProps head maxLevel res
  do
    let predNode := nodes[updateNodeIdx]!
    let new_forward := nodes[found]!.forward[lvl]!
    let new_update_node : Node := { value := (predNode.value), forward := (predNode.forward.set! lvl new_forward) }
    return (nodes.set! (updateNodeIdx) new_update_node)

prove_correct delete_internal by
  loom_solve



method delete (sl : SkipList) (x : Int) return (res : SkipList)
  require skipListProps sl.head sl.maxLevel sl.nodes

  ensures skipListProps res.head res.maxLevel res.nodes
  ensures res.nodes.size = sl.nodes.size
  ensures res.maxLevel = sl.maxLevel
  do
    let (found, update) ← search_internal sl sl.maxLevel x
    if found.isNone then
      return sl

    let mut nodes := sl.nodes
    let mut j := 0
    while j < sl.maxLevel
      invariant skipListProps sl.head sl.maxLevel nodes
      invariant found.get! ≠ sl.head
      invariant found.get! < nodes.size
      invariant j ≤ sl.maxLevel
      invariant nodes.size = sl.nodes.size

      done_with j = sl.maxLevel
      do
        let update_node_idx := update[j]!.get!
        let update_node := nodes[update_node_idx]!

        let curr_forward := update_node.forward[j]!
        if curr_forward.isSome ∧ curr_forward.get! = found.get! then -- nodes[update[j]!] points to the node to delete at level j
          nodes ← delete_internal sl.head sl.maxLevel nodes update_node_idx curr_forward.get! j

        j := j + 1

    return { head := sl.head, maxLevel := sl.maxLevel, nodes := nodes }

prove_correct delete by
  loom_solve




-- =================== insert ===================
@[grind]
lemma insert_internal_newNode_skipListProps
(head maxLevel : ℕ)
(nodes : Array Node)
(newIdx lvl updateNodeIdx : ℕ)
(require_1 : nodes[updateNodeIdx]!.forward[lvl]!.isSome = true →
    nodes[nodes[updateNodeIdx]!.forward[lvl]!.get!]!.value > nodes[newIdx]!.value)
(require_2 : nodes[updateNodeIdx]!.forward[lvl]!.isSome = true → nodes[updateNodeIdx]!.forward[lvl]!.get! < nodes.size)
(require_3 : updateNodeIdx < nodes.size)
(require_4 : newIdx ≠ head)
(require_5 : newIdx < nodes.size)
(require_6 : lvl < maxLevel)
(require_7 : skipListProps head maxLevel nodes) :
 skipListProps head maxLevel
  (nodes.set! newIdx
    { value := nodes[newIdx]!.value, forward := nodes[newIdx]!.forward.set! lvl nodes[updateNodeIdx]!.forward[lvl]! }) := by
  unfold skipListProps
  and_intros
  { grind }
  { grind }
  {
    intro i hi
    unfold nodeAndHeadProps
    and_intros
    { grind }
    {
      intro k hkSize hkForwardSome
      by_cases h1: newIdx = i <;> grind
    }
  }
  {
    intro i hi
    unfold nodeProps
    and_intros
    {
      intro k hkSize hkForwardSome
      by_cases h1 : newIdx = i <;> grind
    }
    {
      grind
    }
    {
      intro k hkSize hkForwardSome
      and_intros <;> by_cases h : i = newIdx <;> grind
    }
  }
  { grind }
  { grind }
  { grind }
  { grind }

-- update the forward pointer at given lvl for the node to be inserted
method insert_internal_newNode (head : Nat) (maxLevel : Nat) (nodes : Array Node) (newIdx : Nat) (lvl : Nat) (updateNodeIdx : Nat) return (res: Array Node)
  require skipListProps head maxLevel nodes
  require lvl < maxLevel

  -- insert node properties
  require newIdx < nodes.size
  require newIdx ≠ head
  require newIdx ≠ updateNodeIdx

  -- predecessor node properties
  require updateNodeIdx < nodes.size
  require nodes[updateNodeIdx]!.forward[lvl]!.isSome → nodes[updateNodeIdx]!.forward[lvl]!.get! < nodes.size
  require nodes[updateNodeIdx]!.forward[lvl]!.isSome → nodes[nodes[updateNodeIdx]!.forward[lvl]!.get!]!.value > nodes[newIdx]!.value

  ensures skipListProps head maxLevel res
  ensures res.size = nodes.size

  -- all other nodes / levels are untouched
  ensures nodes[newIdx]!.value = res[newIdx]!.value
  ensures ∀ k : Nat, k < maxLevel → k ≠ lvl → nodes[newIdx]!.forward[k]!.get! = res[newIdx]!.forward[k]!.get!
  ensures res[newIdx]!.forward[lvl]!.get! = nodes[updateNodeIdx]!.forward[lvl]!.get!
  ensures ∀ k : Nat, k < nodes.size → k ≠ newIdx → nodes[k]! = res[k]!
  do
    let updateNode := nodes[updateNodeIdx]!
    let newNode := nodes[newIdx]!

    -- Update new node to point to the next node at level j (or none if there is no next node at level j)
    let newNodeUpdated := { value := newNode.value, forward := newNode.forward.set! lvl updateNode.forward[lvl]! }
    let newNodes := nodes.set! newIdx newNodeUpdated
    return newNodes

prove_correct insert_internal_newNode by
  loom_solve



@[grind]
lemma insert_internal_updateNode_skipListProps
(head maxLevel : ℕ)
(nodes : Array Node)
(newIdx lvl updateNodeIdx : ℕ)
(require_1 : updateNodeIdx ≠ head → nodes[updateNodeIdx]!.value < nodes[newIdx]!.value)
(require_2 : updateNodeIdx < nodes.size)
(require_3 : newIdx ≠ head)
(require_4 : newIdx < nodes.size)
(require_5 : lvl < maxLevel)
(require_6 : skipListProps head maxLevel nodes) :
 skipListProps head maxLevel
  (nodes.set! updateNodeIdx
    { value := nodes[updateNodeIdx]!.value, forward := nodes[updateNodeIdx]!.forward.set! lvl (some newIdx) }) := by
  unfold skipListProps
  and_intros
  {grind}
  {grind}
  {
    intro i hi
    unfold nodeAndHeadProps
    and_intros
    {grind}
    {
      intro k hkSize hkForwardSome
      and_intros <;>
      {
        by_cases h1 : updateNodeIdx = i
        {
          by_cases h2 : k = lvl <;> grind
        }
        {grind}
      }
    }
  }
  {
    intro i hi
    unfold nodeProps
    and_intros
    {
      intro k hkSize hkForwardSome
      by_cases h1 : i = updateNodeIdx
      {
        by_cases h2 : k = lvl <;> grind
      }
      {grind}
    }
    {grind}
    {
      intro k hkSize khForwardSome
      and_intros <;>
      {
        by_cases h1 : updateNodeIdx = i
        {
          by_cases h2 : k = lvl <;> grind
        }
        {grind}
      }
    }
  }
  {grind}
  {grind}
  {grind}
  {grind}

-- update the forward pointer at a given lvl of the predecessor (at that lvl) for the node to be inserted
method insert_internal_updateNode (head : Nat) (maxLevel : Nat) (nodes : Array Node) (newIdx : Nat) (lvl : Nat) (updateNodeIdx : Nat) return (res: Array Node)
  require skipListProps head maxLevel nodes
  require lvl < maxLevel

  -- insert node properties
  require newIdx < nodes.size
  require newIdx ≠ head

  -- predecessor node properties
  require updateNodeIdx < nodes.size
  require updateNodeIdx ≠ head → nodes[updateNodeIdx]!.value < nodes[newIdx]!.value

  ensures skipListProps head maxLevel res
  ensures res.size = nodes.size

  -- all other nodes / levels are untouched
  ensures nodes[updateNodeIdx]!.value = res[updateNodeIdx]!.value
  ensures res[updateNodeIdx]!.forward[lvl]!.isSome
  ensures res[updateNodeIdx]!.forward[lvl]!.get! = newIdx
  ensures ∀ k : Nat, k < maxLevel → k ≠ lvl → nodes[updateNodeIdx]!.forward[k]! = res[updateNodeIdx]!.forward[k]!
  ensures ∀ k : Nat, k < nodes.size → k ≠ updateNodeIdx → nodes[k]! = res[k]!
  do
    let updateNode := nodes[updateNodeIdx]!

    let updatedPred : Node := { value := updateNode.value, forward := updateNode.forward.set! lvl (some newIdx) }
    let newNodes := nodes.set! updateNodeIdx updatedPred
    return newNodes

prove_correct insert_internal_updateNode by
  loom_solve



-- insertion with a random level
method insert (sl : SkipList) (x : Int) return (res : Option SkipList)
  require skipListProps sl.head sl.maxLevel sl.nodes

  ensures res.isSome → skipListProps res.get!.head res.get!.maxLevel res.get!.nodes
  ensures res.isSome → res.get!.nodes.size = sl.nodes.size + 1
  ensures res.isSome → res.get!.maxLevel = sl.maxLevel
  ensures res.isSome → res.get!.nodes[sl.nodes.size]!.value = x
  do
    -- Check if node is already present, get update array of all nodes needed to be updated to insert
    let (found, update) ← search_internal sl sl.maxLevel x
    if found.isSome then
      return none

    -- Create new node to insert
    let lvl : Nat ← randomLevel sl.maxLevel
    let newIdx : Nat := sl.nodes.size
    let mut newNode : Node ← mkNode x sl
    let mut nodes : Array Node := sl.nodes.push newNode

    -- insert the new node
    -- At this point, we know that update[j]!.forward[j] either points to a node with value greater than x or is none, for all j < lvl
    let mut j := 0
    while j < lvl
      invariant j ≤ lvl
      invariant skipListProps sl.head sl.maxLevel nodes
      invariant nodes.size = sl.nodes.size + 1
      invariant ∀ k : Nat, k < sl.maxLevel → update[k]!.get! ≠ newIdx
      invariant nodes[newIdx]!.value = x
      invariant ∀ k : Nat, k ≥ j → k < sl.maxLevel → nodes[update[k]!.get!]!.forward[k]!.isSome → nodes[nodes[update[k]!.get!]!.forward[k]!.get!]!.value > nodes[newIdx]!.value
      invariant ∀ k : Nat, k < sl.maxLevel → update[k]!.get! ≠ sl.head → nodes[update[k]!.get!]!.value < nodes[newIdx]!.value
      done_with j = lvl
      do
        -- update newNode such that newNode.forward[j] points to same node as update[j].forward[j]
        nodes ← insert_internal_newNode sl.head sl.maxLevel nodes newIdx j update[j]!.get!

        -- Update predecessor to point to the new node at level j
        -- Predecessor may be head pointing to none or some node with value > x, or it can be any node with a value < x pointing to none or some node with value > x, but not to a node with value = x
        nodes ← insert_internal_updateNode sl.head sl.maxLevel nodes newIdx j update[j]!.get!

        j := j + 1

    return some { head := sl.head, maxLevel := sl.maxLevel, nodes := nodes}

set_option maxHeartbeats 1000000 in
prove_correct insert by
  loom_solve




--TESTING
def emptySkipList := (mkSkipList MAX_LEVEL).extract
#eval emptySkipList


-- The skip list should remain ordered when inserting
def unordered_insert1 := (insert emptySkipList 90).extract.get!
#eval unordered_insert1
def unordered_insert2 := (insert unordered_insert1 (-1)).extract.get!
#eval unordered_insert2
def unordered_insert3 := (insert unordered_insert2 100).extract.get!
#eval unordered_insert3
def unordered_insert4 := (insert unordered_insert3 0).extract.get!
#eval unordered_insert4
def unordered_insert5 := (insert unordered_insert4 87).extract.get!
#eval unordered_insert5
def unordered_insert6 := (insert unordered_insert5 1).extract.get!
#eval unordered_insert6
def unordered_insert7 := (insert unordered_insert6 5).extract.get!
#eval unordered_insert7
def unordered_insert8 := (insert unordered_insert7 2).extract.get!
#eval unordered_insert8
def unordered_insert9 := (insert unordered_insert8 99).extract.get!
#eval unordered_insert9


-- Inserting already existing values
--  returns "none"
def existing_insert1 := (insert unordered_insert9 90).extract
#eval existing_insert1
def existing_insert2 := (insert unordered_insert9 (-1)).extract
#eval existing_insert2
def existing_insert3 := (insert unordered_insert9 100).extract
#eval existing_insert3
def existing_insert4 := (insert unordered_insert9 0).extract
#eval existing_insert4
def existing_insert5 := (insert unordered_insert9 87).extract
#eval existing_insert5
def existing_insert6 := (insert unordered_insert9 1).extract
#eval existing_insert6
def existing_insert7 := (insert unordered_insert9 5).extract
#eval existing_insert7
def existing_insert8 := (insert unordered_insert9 2).extract
#eval existing_insert8
def existing_insert9 := (insert unordered_insert9 99).extract
#eval existing_insert9


-- Searching inserted values
--  should return "some 1" to "some 9" counting upwards, meaning the index inside the array
def search_res_1 := (search unordered_insert9 90).extract
#eval search_res_1
def search_res_2 := (search unordered_insert9 (-1)).extract
#eval search_res_2
def search_res_3 := (search unordered_insert9 100).extract
#eval search_res_3
def search_res_4 := (search unordered_insert9 0).extract
#eval search_res_4
def search_res_5 := (search unordered_insert9 87).extract
#eval search_res_5
def search_res_6 := (search unordered_insert9 1).extract
#eval search_res_6
def search_res_7 := (search unordered_insert9 5).extract
#eval search_res_7
def search_res_8 := (search unordered_insert9 2).extract
#eval search_res_8
def search_res_9 := (search unordered_insert9 99).extract
#eval search_res_9


-- Searching values that were never inserted
--  should return "none"
def search_non_existing1 := (search unordered_insert9 3).extract
#eval search_non_existing1
def search_non_existing2 := (search unordered_insert9 77).extract
#eval search_non_existing2
def search_non_existing3 := (search unordered_insert9 (-5)).extract
#eval search_non_existing3
def search_non_existing4 := (search unordered_insert9 88).extract
#eval search_non_existing4


-- Deleting nodes and searching deleted nodes
--  deleted nodes stay in the array, but search doesn't find them anymore and should return "none"
def delete_unordered1 := (delete unordered_insert9 87).extract
#eval delete_unordered1
#eval (search delete_unordered1 87).extract
def delete_unordered2 := (delete delete_unordered1 (-1)).extract --head
#eval delete_unordered2
#eval (search delete_unordered2 (-1)).extract
def delete_unordered3 := (delete delete_unordered2 5).extract
#eval delete_unordered3
#eval (search delete_unordered3 5).extract
def delete_unordered4 := (delete delete_unordered3 100).extract --tail
#eval delete_unordered4
#eval (search delete_unordered4 87).extract
#eval (search delete_unordered4 (-1)).extract
#eval (search delete_unordered4 5).extract
#eval (search delete_unordered4 100).extract
-- search non-deleted nodes still available
#eval (search delete_unordered4 90).extract
#eval (search delete_unordered4 0).extract
#eval (search delete_unordered4 1).extract
#eval (search delete_unordered4 2).extract
#eval (search delete_unordered4 99).extract


-- deleting values that were never in the skip list does nothing
--  should return "true"
#eval (delete delete_unordered4 55).extract == delete_unordered4
#eval (delete delete_unordered4 3).extract == delete_unordered4
#eval (delete delete_unordered4 500).extract == delete_unordered4
#eval (delete delete_unordered4 (-7)).extract == delete_unordered4


-- deleting nodes that were once inserted but previously already deleted does nothing
--  should return "true"
#eval (delete delete_unordered4 87).extract == delete_unordered4
#eval (delete delete_unordered4 (-1)).extract == delete_unordered4
#eval (delete delete_unordered4 5).extract == delete_unordered4
#eval (delete delete_unordered4 100).extract == delete_unordered4


-- Inserting nodes that were inserted once but deleted makes them available for search again
--  The "heap" array should contain the deleted node and the newly inserted node, with
--  the deleted one being unreachable from head
def insert_deleted_1 := (insert delete_unordered4 87).extract.get!
#eval insert_deleted_1
#eval (search insert_deleted_1 87).extract
def insert_deleted_2 := (insert insert_deleted_1 (-1)).extract.get!
#eval insert_deleted_2
#eval (search insert_deleted_2 (-1)).extract
def insert_deleted_3 := (insert insert_deleted_2 5).extract.get!
#eval insert_deleted_3
#eval (search insert_deleted_3 5).extract
def insert_deleted_4 := (insert insert_deleted_3 100).extract.get!
#eval insert_deleted_4
#eval (search insert_deleted_4 100).extract


end SkipListVelvet
