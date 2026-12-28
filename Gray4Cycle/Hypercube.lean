/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Hypercube Q₂ and the 2-faces of Qₙ

Vertices of the square Q₂ are the four binary strings `00, 01, 10, 11`, encoded as
`Fin 4` by the integer whose bits they are. Bit `0` is the low bit and bit `1` is the
high bit, read with `Nat.testBit`. Two vertices are adjacent when they differ in
exactly one bit.

Vertices of Qₙ are functions `Fin n → Bool`. Two vertices are adjacent when they
differ in exactly one coordinate.
-/

namespace Gray4Cycle

/-! ## The square Q₂ -/

/-- Bit `k` of the binary label of `x : Fin 4`. -/
def bit (x : Fin 4) (k : Nat) : Bool := x.val.testBit k

/-- Hamming distance of two vertices of Q₂, counted on the two bits. -/
def hamming2 (x y : Fin 4) : Nat :=
  (if bit x 0 == bit y 0 then 0 else 1) + (if bit x 1 == bit y 1 then 0 else 1)

/-- Single-bit-flip adjacency on Q₂: Hamming distance exactly one. -/
def adj2 (x y : Fin 4) : Prop := hamming2 x y = 1

instance (x y : Fin 4) : Decidable (adj2 x y) :=
  inferInstanceAs (Decidable (hamming2 x y = 1))

/-- `0` and `3` differ in both bits: their Hamming distance is `2`. -/
theorem hamming_zero_three : hamming2 0 3 = 2 := by decide

/-- `0` and `3` are not adjacent in Q₂. -/
theorem not_adj_zero_three : ¬ adj2 0 3 := by decide

/-- `1` and `2` differ in both bits. -/
theorem hamming_one_two : hamming2 1 2 = 2 := by decide

theorem not_adj_one_two : ¬ adj2 1 2 := by decide

/-- A 4-cycle of Q₂: four pairwise distinct vertices, consecutive vertices adjacent,
and the last adjacent to the first. -/
def IsFourCycle2 (a b c d : Fin 4) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    adj2 a b ∧ adj2 b c ∧ adj2 c d ∧ adj2 d a

instance (a b c d : Fin 4) : Decidable (IsFourCycle2 a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The Gray walk `0 → 1 → 3 → 2 → 0` is a 4-cycle in Q₂. -/
theorem gray_is_four_cycle : IsFourCycle2 0 1 3 2 := by decide

/-- The eight dihedral images of `(0, 1, 3, 2)`: four cyclic shifts, and four cyclic
shifts of the reversal `(0, 2, 3, 1)`. -/
def DihedralImage (a b c d : Fin 4) : Prop :=
  (a = 0 ∧ b = 1 ∧ c = 3 ∧ d = 2) ∨
  (a = 1 ∧ b = 3 ∧ c = 2 ∧ d = 0) ∨
  (a = 3 ∧ b = 2 ∧ c = 0 ∧ d = 1) ∨
  (a = 2 ∧ b = 0 ∧ c = 1 ∧ d = 3) ∨
  (a = 0 ∧ b = 2 ∧ c = 3 ∧ d = 1) ∨
  (a = 2 ∧ b = 3 ∧ c = 1 ∧ d = 0) ∨
  (a = 3 ∧ b = 1 ∧ c = 0 ∧ d = 2) ∨
  (a = 1 ∧ b = 0 ∧ c = 2 ∧ d = 3)

instance (a b c d : Fin 4) : Decidable (DihedralImage a b c d) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- Every dihedral image of the Gray cycle is itself a 4-cycle. -/
theorem dihedral_image_is_four_cycle :
    ∀ a b c d : Fin 4, DihedralImage a b c d → IsFourCycle2 a b c d := by
  decide

/-- **Uniqueness up to dihedral symmetry.** Every 4-cycle of Q₂ is one of the eight
dihedral images of `(0, 1, 3, 2)`. -/
theorem four_cycle_unique_up_to_dihedral :
    ∀ a b c d : Fin 4, IsFourCycle2 a b c d → DihedralImage a b c d := by
  decide

/-- The 4-cycles of Q₂ are exactly the dihedral images of the Gray cycle. -/
theorem four_cycle_iff_dihedral :
    ∀ a b c d : Fin 4, IsFourCycle2 a b c d ↔ DihedralImage a b c d := by
  decide

/-! ## The hypercube Qₙ -/

/-- Flip coordinate `i` of a vertex of Qₙ. -/
def flip {n : Nat} (i : Fin n) (v : Fin n → Bool) : Fin n → Bool :=
  fun k => if k = i then !v k else v k

/-- Single-coordinate-flip adjacency on Qₙ. -/
def adjN {n : Nat} (u v : Fin n → Bool) : Prop :=
  ∃ i : Fin n, u i ≠ v i ∧ ∀ k : Fin n, k ≠ i → u k = v k

theorem flip_same {n : Nat} (i : Fin n) (v : Fin n → Bool) : flip i v i = !v i := by
  simp [flip]

theorem flip_other {n : Nat} {i k : Fin n} (v : Fin n → Bool) (h : k ≠ i) :
    flip i v k = v k := by
  simp [flip, h]

theorem not_eq_not_self (b : Bool) : (!b) ≠ b := by
  cases b <;> decide

theorem eq_of_not_eq_not (a b : Bool) (h : (!a) = (!b)) : a = b := by
  cases a <;> cases b <;> simp_all

theorem flip_flip_same {n : Nat} (i : Fin n) (v : Fin n → Bool) :
    flip i (flip i v) = v := by
  funext k
  by_cases h : k = i
  · subst h
    simp [flip]
  · simp [flip, h]

theorem flip_comm {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    flip i (flip j v) = flip j (flip i v) := by
  funext k
  unfold flip
  by_cases hi : k = i <;> by_cases hj : k = j
  · subst hi; subst hj; simp
  · subst hi; simp [hj]
  · subst hj; simp [hi]
  · simp [hi, hj]

theorem flip_ne_self {n : Nat} (i : Fin n) (v : Fin n → Bool) : flip i v ≠ v := by
  intro h
  have hi := congrFun h i
  rw [flip_same] at hi
  exact not_eq_not_self (v i) hi

theorem flip_ne_flip {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    flip i v ≠ flip j v := by
  intro h
  have hi := congrFun h i
  rw [flip_same, flip_other v hij] at hi
  exact not_eq_not_self (v i) hi

theorem flip_ne_flip_both {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    flip i v ≠ flip i (flip j v) := by
  intro h
  have hj := congrFun h j
  have hji : j ≠ i := fun e => hij e.symm
  rw [flip_other v hji, flip_other (flip j v) hji, flip_same] at hj
  exact not_eq_not_self (v j) hj.symm

theorem self_ne_flip_both {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    v ≠ flip i (flip j v) := by
  intro h
  have hi := congrFun h i
  rw [flip_same, flip_other v hij] at hi
  exact not_eq_not_self (v i) hi.symm

theorem adjN_self_flip {n : Nat} (i : Fin n) (v : Fin n → Bool) : adjN v (flip i v) := by
  refine ⟨i, ?_, ?_⟩
  · rw [flip_same]
    exact fun e => not_eq_not_self (v i) e.symm
  · intro k hk
    rw [flip_other v hk]

theorem adjN_symm {n : Nat} {u v : Fin n → Bool} (h : adjN u v) : adjN v u := by
  obtain ⟨i, hne, hrest⟩ := h
  exact ⟨i, fun e => hne e.symm, fun k hk => (hrest k hk).symm⟩

/-- A neighbour that differs from `u` exactly at coordinate `i` is `flip i u`. -/
theorem eq_flip_of_differs_exactly {n : Nat} {u v : Fin n → Bool} {i : Fin n}
    (hne : u i ≠ v i) (hrest : ∀ k, k ≠ i → u k = v k) : v = flip i u := by
  funext k
  by_cases hk : k = i
  · subst hk
    rw [flip_same]
    cases hu : u k <;> cases hv : v k
    · exact absurd (by rw [hu, hv]) hne
    · rfl
    · rfl
    · exact absurd (by rw [hu, hv]) hne
  · rw [flip_other u hk]
    exact (hrest k hk).symm

/-- Adjacency to `u` means being the flip of `u` in some coordinate. -/
theorem adjN_iff_exists_flip {n : Nat} (u v : Fin n → Bool) :
    adjN u v ↔ ∃ i : Fin n, v = flip i u := by
  constructor
  · intro h
    obtain ⟨i, hne, hrest⟩ := h
    exact ⟨i, eq_flip_of_differs_exactly hne hrest⟩
  · intro h
    obtain ⟨i, hv⟩ := h
    subst hv
    exact adjN_self_flip i u

theorem flip_inj_coord {n : Nat} {i j : Fin n} (v : Fin n → Bool)
    (h : flip i v = flip j v) : i = j := by
  by_cases hij : i = j
  · exact hij
  · exact absurd h (flip_ne_flip hij v)

/-- The vertex of the 2-face labelled by a vertex of Q₂:
`0 ↦ v`, `1 ↦ flip i v`, `2 ↦ flip j v`, `3 ↦ flip i (flip j v)`. -/
def faceVertex {n : Nat} (i j : Fin n) (v : Fin n → Bool) : Fin 4 → (Fin n → Bool) :=
  fun x =>
    match x.val with
    | 0 => v
    | 1 => flip i v
    | 2 => flip j v
    | _ => flip i (flip j v)

/-- Membership in the 2-face spanned by coordinates `i` and `j` through `v`. -/
def OnFace {n : Nat} (i j : Fin n) (v w : Fin n → Bool) : Prop :=
  w = v ∨ w = flip i v ∨ w = flip j v ∨ w = flip i (flip j v)

theorem faceVertex_zero {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    faceVertex i j v 0 = v := rfl
theorem faceVertex_one {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    faceVertex i j v 1 = flip i v := rfl
theorem faceVertex_two {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    faceVertex i j v 2 = flip j v := rfl
theorem faceVertex_three {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    faceVertex i j v 3 = flip i (flip j v) := rfl

/-- Case split on a vertex of Q₂. -/
theorem fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have h : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by
    have := x.isLt
    omega
  rcases h with h | h | h | h
  · left; exact Fin.ext h
  · right; left; exact Fin.ext h
  · right; right; left; exact Fin.ext h
  · right; right; right; exact Fin.ext h

theorem face_flip_j_both {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    flip j v ≠ flip i (flip j v) := by
  have h := flip_ne_flip_both (i := j) (j := i) (fun e => hij e.symm) v
  rw [flip_comm j i v] at h
  exact h

theorem faceVertex_injective {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    ∀ x y : Fin 4, faceVertex i j v x = faceVertex i j v y → x = y := by
  intro x y h
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl
  · rfl
  · exact absurd h (flip_ne_self i v).symm
  · exact absurd h (flip_ne_self j v).symm
  · exact absurd h (self_ne_flip_both hij v)
  · exact absurd h (flip_ne_self i v)
  · rfl
  · exact absurd h (flip_ne_flip hij v)
  · exact absurd h (flip_ne_flip_both hij v)
  · exact absurd h (flip_ne_self j v)
  · exact absurd h (flip_ne_flip hij v).symm
  · rfl
  · exact absurd h (face_flip_j_both hij v)
  · exact absurd h (self_ne_flip_both hij v).symm
  · exact absurd h (flip_ne_flip_both hij v).symm
  · exact absurd h (face_flip_j_both hij v).symm
  · rfl

theorem faceVertex_onFace {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    ∀ x : Fin 4, OnFace i j v (faceVertex i j v x) := by
  intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

theorem onFace_hit {n : Nat} (i j : Fin n) (v w : Fin n → Bool) (h : OnFace i j v w) :
    ∃ x : Fin 4, faceVertex i j v x = w := by
  rcases h with h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩

/-! ### Which pairs of face vertices are adjacent -/

theorem adjN_flip_then_j {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    adjN (flip i v) (flip j (flip i v)) :=
  adjN_self_flip j (flip i v)

theorem flip_j_flip_i {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    flip j (flip i v) = flip i (flip j v) :=
  (flip_comm i j v).symm

theorem ne_not_of_eq (b : Bool) (h : b = !b) : False :=
  not_eq_not_self b h.symm

/-- `v` is not adjacent to the double flip: they differ in two coordinates. -/
theorem not_adjN_self_both {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    ¬ adjN v (flip i (flip j v)) := by
  intro h
  obtain ⟨k, hk⟩ := (adjN_iff_exists_flip v (flip i (flip j v))).mp h
  have hji : j ≠ i := fun e => hij e.symm
  by_cases hki : k = i
  · subst hki
    have hj := congrFun hk j
    rw [flip_other v hji, flip_other (flip j v) hji, flip_same] at hj
    exact ne_not_of_eq (v j) hj.symm
  · by_cases hkj : k = j
    · subst hkj
      have hi := congrFun hk i
      rw [flip_other v hij, flip_same, flip_other v hij] at hi
      exact not_eq_not_self (v i) hi
    · have hk' := congrFun hk k
      rw [flip_same, flip_other (flip j v) hki, flip_other v hkj] at hk'
      exact ne_not_of_eq (v k) hk'

/-- `flip i v` is not adjacent to `flip j v`: they differ in two coordinates. -/
theorem not_adjN_flip_i_flip_j {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    ¬ adjN (flip i v) (flip j v) := by
  intro h
  obtain ⟨k, hk⟩ := (adjN_iff_exists_flip (flip i v) (flip j v)).mp h
  by_cases hki : k = i
  · subst hki
    rw [flip_flip_same] at hk
    exact flip_ne_self j v hk
  · by_cases hkj : k = j
    · subst hkj
      have hi := congrFun hk i
      rw [flip_other (flip i v) hij, flip_same, flip_other v hij] at hi
      exact ne_not_of_eq (v i) hi
    · have hk' := congrFun hk k
      rw [flip_same, flip_other v hki, flip_other v hkj] at hk'
      exact ne_not_of_eq (v k) hk'

theorem adjN_flip_i_both {n : Nat} {i j : Fin n} (v : Fin n → Bool) :
    adjN (flip i v) (flip i (flip j v)) := by
  have h := adjN_self_flip j (flip i v)
  rw [← flip_comm i j v] at h
  exact h

theorem adjN_both_flip_j {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    adjN (flip i (flip j v)) (flip j v) :=
  adjN_symm (adjN_self_flip i (flip j v))

theorem not_adjN_self {n : Nat} (u : Fin n → Bool) : ¬ adjN u u := by
  intro h
  obtain ⟨k, hne, _⟩ := h
  exact hne rfl

/-- Adjacency is preserved and reflected by the face labelling. -/
theorem faceVertex_adj_iff {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    ∀ x y : Fin 4, adj2 x y ↔ adjN (faceVertex i j v x) (faceVertex i j v y) := by
  intro x y
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases y with rfl | rfl | rfl | rfl
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_self v)⟩
  · exact ⟨fun _ => adjN_self_flip i v, fun _ => by decide⟩
  · exact ⟨fun _ => adjN_self_flip j v, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_self_both hij v)⟩
  · exact ⟨fun _ => adjN_symm (adjN_self_flip i v), fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_self (flip i v))⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_flip_i_flip_j hij v)⟩
  · exact ⟨fun _ => adjN_flip_i_both (i := i) (j := j) v, fun _ => by decide⟩
  · exact ⟨fun _ => adjN_symm (adjN_self_flip j v), fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (fun hh => not_adjN_flip_i_flip_j hij v (adjN_symm hh))⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_self (flip j v))⟩
  · exact ⟨fun _ => adjN_symm (adjN_both_flip_j i j v), fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (fun hh => not_adjN_self_both hij v (adjN_symm hh))⟩
  · exact ⟨fun _ => adjN_symm (adjN_flip_i_both (i := i) (j := j) v), fun _ => by decide⟩
  · exact ⟨fun _ => adjN_both_flip_j i j v, fun _ => by decide⟩
  · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_adjN_self (flip i (flip j v)))⟩

/-- The boundary walk of the 2-face, `v → flip i v → flip i (flip j v) → flip j v → v`,
is a 4-cycle of Qₙ: consecutive vertices are adjacent and the four vertices are distinct. -/
theorem face_boundary_is_cycle {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    adjN v (flip i v) ∧
    adjN (flip i v) (flip i (flip j v)) ∧
    adjN (flip i (flip j v)) (flip j v) ∧
    adjN (flip j v) v ∧
    v ≠ flip i v ∧ v ≠ flip i (flip j v) ∧ v ≠ flip j v ∧
    flip i v ≠ flip i (flip j v) ∧ flip i v ≠ flip j v ∧
    flip i (flip j v) ≠ flip j v :=
  ⟨adjN_self_flip i v,
   adjN_flip_i_both (i := i) (j := j) v,
   adjN_both_flip_j i j v,
   adjN_symm (adjN_self_flip j v),
   (flip_ne_self i v).symm,
   self_ne_flip_both hij v,
   (flip_ne_self j v).symm,
   flip_ne_flip_both hij v,
   flip_ne_flip hij v,
   (face_flip_j_both hij v).symm⟩

/-- **Every 2-face of Qₙ is isomorphic to Q₂.** For distinct coordinates `i ≠ j` and any
base vertex `v`, the labelling `0 ↦ v`, `1 ↦ flip i v`, `2 ↦ flip j v`,
`3 ↦ flip i (flip j v)` is a bijection from Q₂ onto the 2-face, and it preserves and
reflects adjacency. It carries the Gray cycle `0 → 1 → 3 → 2 → 0` to the boundary walk
`v → flip i v → flip i (flip j v) → flip j v → v`. -/
theorem two_face_iso_Q2 {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    (∀ x y : Fin 4, faceVertex i j v x = faceVertex i j v y → x = y) ∧
    (∀ x : Fin 4, OnFace i j v (faceVertex i j v x)) ∧
    (∀ w, OnFace i j v w → ∃ x : Fin 4, faceVertex i j v x = w) ∧
    (∀ x y : Fin 4, adj2 x y ↔ adjN (faceVertex i j v x) (faceVertex i j v y)) ∧
    faceVertex i j v 0 = v ∧
    faceVertex i j v 1 = flip i v ∧
    faceVertex i j v 3 = flip i (flip j v) ∧
    faceVertex i j v 2 = flip j v :=
  ⟨faceVertex_injective hij v,
   faceVertex_onFace i j v,
   onFace_hit i j v,
   faceVertex_adj_iff hij v,
   rfl, rfl, rfl, rfl⟩

/-- The image of the Gray 4-cycle under the face labelling is the boundary 4-cycle of the face. -/
theorem face_carries_gray_cycle {n : Nat} {i j : Fin n} (hij : i ≠ j) (v : Fin n → Bool) :
    IsFourCycle2 0 1 3 2 ∧
    adjN (faceVertex i j v 0) (faceVertex i j v 1) ∧
    adjN (faceVertex i j v 1) (faceVertex i j v 3) ∧
    adjN (faceVertex i j v 3) (faceVertex i j v 2) ∧
    adjN (faceVertex i j v 2) (faceVertex i j v 0) :=
  ⟨gray_is_four_cycle,
   (faceVertex_adj_iff hij v 0 1).mp (by decide),
   (faceVertex_adj_iff hij v 1 3).mp (by decide),
   (faceVertex_adj_iff hij v 3 2).mp (by decide),
   (faceVertex_adj_iff hij v 2 0).mp (by decide)⟩

end Gray4Cycle
