import Init

/- A small model of shared references, one-shot resolution and continuous
   dispatch. Addresses denote identity. Slots model ordinary data properties.
   An adopted promise can still be pending after the resolver is locked. -/
namespace TsrsLaws

abbrev Address := Nat
abbrev Key := Nat
abbrev Heap (V : Type) := Address → Key → Option V

def write {V : Type} (h : Heap V) (a : Address) (k : Key) (v : V) : Heap V :=
  fun b j => if b = a ∧ j = k then some v else h b j

theorem alias_read {V : Type} (h : Heap V) (a b : Address) (k : Key) (v : V)
    (alias : b = a) : write h a k v b k = some v := by
  simp [write, alias]

theorem frame {V : Type} (h : Heap V) (a b : Address) (k j : Key) (v : V)
    (outside : b ≠ a ∨ j ≠ k) : write h a k v b j = h b j := by
  cases outside with
  | inl other => simp [write, other]
  | inr other => simp [write, other]

inductive Resolution where
  | fulfilled (value : Nat)
  | rejected (reason : Nat)
  | adopting (target : Address)

def resolve (slot : Option Resolution) (choice : Resolution) : Option Resolution :=
  match slot with
  | some prior => some prior
  | none => some choice

theorem first_wins (first later : Resolution) :
    resolve (resolve none first) later = some first := by
  rfl

-- The scheduler may choose any source at every step. A pending transition
-- must strictly decrease the same natural rank regardless of the choice.
theorem eventually_settled (rank : Nat → Nat) (pending : Nat → Prop)
    (progress : ∀ i, pending i → pending (i+1) → rank (i+1) < rank i) :
    ∃ i, ¬ pending i := by
  apply Classical.byContradiction
  intro absent
  have live : ∀ i, pending i :=
    fun i => Classical.byContradiction (fun stopped => absent ⟨i, stopped⟩)
  have impossible : ∀ n i : Nat, rank i < n → False := by
    intro n
    induction n with
    | zero =>
      intro i hi
      exact Nat.not_lt_zero _ hi
    | succ n ih =>
      intro i hi
      have step := progress i (live i) (live (i+1))
      exact ih (i+1) (Nat.lt_of_lt_of_le step (Nat.le_of_lt_succ hi))
  exact impossible (rank 0 + 1) 0 (Nat.lt_succ_self _)

end TsrsLaws
