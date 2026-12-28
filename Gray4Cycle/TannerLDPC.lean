/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

/-!
# Tanner graphs of binary parity-check matrices and the C₄-free criterion

A binary parity-check matrix is `H : Fin m → Fin n → Bool`. Its Tanner graph is the
bipartite graph with check nodes `Fin m` and variable nodes `Fin n`, with check `i`
adjacent to variable `j` exactly when `H i j = true`.
-/

namespace Gray4Cycle

/-- Nodes of a Tanner graph. -/
inductive TannerNode (m n : Nat) where
  | check : Fin m → TannerNode m n
  | var : Fin n → TannerNode m n
  deriving DecidableEq

/-- Tanner adjacency: a check is adjacent to a variable exactly when the entry is `true`.
There are no edges within either part. -/
def tannerAdj {m n : Nat} (H : Fin m → Fin n → Bool) : TannerNode m n → TannerNode m n → Prop
  | .check i, .var j => H i j = true
  | .var j, .check i => H i j = true
  | _, _ => False

/-- The side of the bipartition: `true` for check nodes. -/
def isCheck {m n : Nat} : TannerNode m n → Bool
  | .check _ => true
  | .var _ => false

/-- The Tanner graph is bipartite: every edge joins a check node to a variable node. -/
theorem tanner_bipartite {m n : Nat} (H : Fin m → Fin n → Bool) :
    ∀ a b, tannerAdj H a b → isCheck a ≠ isCheck b := by
  intro a b h
  cases a <;> cases b <;> simp [tannerAdj, isCheck] at h ⊢

/-- A 4-cycle in the Tanner graph: two distinct checks and two distinct variables,
all four incidences present. -/
def HasTannerFourCycle {m n : Nat} (H : Fin m → Fin n → Bool) : Prop :=
  ∃ i1 i2 : Fin m, ∃ j1 j2 : Fin n,
    i1 ≠ i2 ∧ j1 ≠ j2 ∧
    H i1 j1 = true ∧ H i1 j2 = true ∧ H i2 j1 = true ∧ H i2 j2 = true

/-- The Tanner graph is C₄-free. -/
def C4Free {m n : Nat} (H : Fin m → Fin n → Bool) : Prop := ¬ HasTannerFourCycle H

/-- Two distinct rows share at least two `true` columns. -/
def RowsShareTwo {m n : Nat} (H : Fin m → Fin n → Bool) : Prop :=
  ∃ i1 i2 : Fin m, i1 ≠ i2 ∧ ∃ j1 j2 : Fin n, j1 ≠ j2 ∧
    H i1 j1 = true ∧ H i2 j1 = true ∧ H i1 j2 = true ∧ H i2 j2 = true

/-- Number of columns among the first `k` in which rows `i1` and `i2` are both `true`. -/
def overlapBelow {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    overlapBelow H i1 i2 k +
      (if h : k < n then (if H i1 ⟨k, h⟩ && H i2 ⟨k, h⟩ then 1 else 0) else 0)

/-- Number of columns in which two rows are both `true`. -/
def rowOverlap {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) : Nat :=
  overlapBelow H i1 i2 n

/-- Column `j` is a shared `true` column of the two rows. -/
def shared {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) (j : Fin n) : Prop :=
  H i1 j = true ∧ H i2 j = true

theorem overlapBelow_succ {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) (k : Nat) :
    overlapBelow H i1 i2 (k + 1) =
      overlapBelow H i1 i2 k +
        (if h : k < n then (if H i1 ⟨k, h⟩ && H i2 ⟨k, h⟩ then 1 else 0) else 0) := rfl

theorem overlapBelow_mono_step {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) (k : Nat) :
    overlapBelow H i1 i2 k ≤ overlapBelow H i1 i2 (k + 1) := by
  rw [overlapBelow_succ]
  exact Nat.le_add_right _ _

theorem overlapBelow_mono {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) :
    ∀ a b, a ≤ b → overlapBelow H i1 i2 a ≤ overlapBelow H i1 i2 b := by
  intro a b hab
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp hab
    subst this; exact Nat.le_refl _
  | succ b ih =>
    by_cases h : a = b + 1
    · subst h; exact Nat.le_refl _
    · have : a ≤ b := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hab h)
      exact Nat.le_trans (ih this) (overlapBelow_mono_step H i1 i2 b)

/-- A shared column below the bound contributes to the count. -/
theorem shared_le_overlapBelow {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m)
    (j : Fin n) (hj : shared H i1 i2 j) :
    ∀ k, j.val < k → 1 ≤ overlapBelow H i1 i2 k := by
  intro k
  induction k with
  | zero => intro h; exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    intro hlt
    rw [overlapBelow_succ]
    by_cases hjk : j.val = k
    · have hkn : k < n := hjk ▸ j.isLt
      have hcol : (⟨k, hkn⟩ : Fin n) = j := Fin.ext hjk.symm
      have : (if h : k < n then (if H i1 ⟨k, h⟩ && H i2 ⟨k, h⟩ then 1 else 0) else 0) = 1 := by
        rw [dif_pos hkn]
        have h1 : H i1 ⟨k, hkn⟩ = true := by rw [hcol]; exact hj.1
        have h2 : H i2 ⟨k, hkn⟩ = true := by rw [hcol]; exact hj.2
        simp [h1, h2]
      omega
    · have : j.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) hjk
      have := ih this
      omega

/-- If the count below `k` is positive, some shared column has index below `k`. -/
theorem overlapBelow_pos_shared {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) :
    ∀ k, 1 ≤ overlapBelow H i1 i2 k → ∃ j : Fin n, j.val < k ∧ shared H i1 i2 j := by
  intro k
  induction k with
  | zero =>
    intro h
    simp [overlapBelow] at h
  | succ k ih =>
    intro h
    rw [overlapBelow_succ] at h
    by_cases hkn : k < n
    · by_cases hb : H i1 ⟨k, hkn⟩ && H i2 ⟨k, hkn⟩
      · refine ⟨⟨k, hkn⟩, Nat.lt_succ_self k, ?_, ?_⟩
        · exact (Bool.and_eq_true _ _).mp hb |>.1
        · exact (Bool.and_eq_true _ _).mp hb |>.2
      · rw [dif_pos hkn, if_neg hb] at h
        obtain ⟨j, hj, hs⟩ := ih (by omega)
        exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩
    · rw [dif_neg hkn] at h
      obtain ⟨j, hj, hs⟩ := ih (by omega)
      exact ⟨j, Nat.lt_succ_of_lt hj, hs⟩

/-- Two distinct shared columns force the overlap count to be at least two. -/
theorem two_shared_overlap {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m)
    {j1 j2 : Fin n} (hne : j1 ≠ j2) (h1 : shared H i1 i2 j1) (h2 : shared H i1 i2 j2) :
    2 ≤ rowOverlap H i1 i2 := by
  -- order the two indices
  have key : ∀ a b : Fin n, a.val < b.val → shared H i1 i2 a → shared H i1 i2 b →
      2 ≤ rowOverlap H i1 i2 := by
    intro a b hab ha hb
    have hbn : b.val < n := b.isLt
    -- count up to b.val is at least 1, and column b adds 1
    have hprev : 1 ≤ overlapBelow H i1 i2 b.val :=
      shared_le_overlapBelow H i1 i2 a ha b.val hab
    have hstep : overlapBelow H i1 i2 (b.val + 1) = overlapBelow H i1 i2 b.val + 1 := by
      rw [overlapBelow_succ, dif_pos hbn]
      have e : (⟨b.val, hbn⟩ : Fin n) = b := Fin.ext rfl
      have hb1 : H i1 ⟨b.val, hbn⟩ = true := by rw [e]; exact hb.1
      have hb2 : H i2 ⟨b.val, hbn⟩ = true := by rw [e]; exact hb.2
      simp [hb1, hb2]
    have hmono : overlapBelow H i1 i2 (b.val + 1) ≤ overlapBelow H i1 i2 n :=
      overlapBelow_mono H i1 i2 _ _ (Nat.succ_le_of_lt hbn)
    unfold rowOverlap
    omega
  by_cases hlt : j1.val < j2.val
  · exact key j1 j2 hlt h1 h2
  · have hne' : j1.val ≠ j2.val := fun e => hne (Fin.ext e)
    have : j2.val < j1.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne')
    exact key j2 j1 this h2 h1

/-- If the overlap count is at least two, two distinct shared columns exist. -/
theorem overlap_two_shared {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m)
    (h : 2 ≤ rowOverlap H i1 i2) :
    ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ shared H i1 i2 j1 ∧ shared H i1 i2 j2 := by
  -- find the largest? Walk down: if count ≥ 2 at n, some prefix has count = 1 then a later shared column, or induct.
  -- Prove a stronger statement: if overlapBelow k ≥ 2 then two distinct shared columns below k.
  have strong : ∀ k, 2 ≤ overlapBelow H i1 i2 k →
      ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ j1.val < k ∧ j2.val < k ∧
        shared H i1 i2 j1 ∧ shared H i1 i2 j2 := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp [overlapBelow] at hk
    | succ k ih =>
      intro hk
      rw [overlapBelow_succ] at hk
      by_cases hkn : k < n
      · by_cases hb : H i1 ⟨k, hkn⟩ && H i2 ⟨k, hkn⟩
        · rw [dif_pos hkn, if_pos hb] at hk
          -- previous count ≥ 1, so a previous shared column exists, distinct from k
          obtain ⟨j, hj, hs⟩ := overlapBelow_pos_shared H i1 i2 k (by omega)
          refine ⟨j, ⟨k, hkn⟩, ?_, Nat.lt_succ_of_lt hj, Nat.lt_succ_self k, hs, ?_, ?_⟩
          · intro e
            have : j.val = k := congrArg Fin.val e
            omega
          · exact (Bool.and_eq_true _ _).mp hb |>.1
          · exact (Bool.and_eq_true _ _).mp hb |>.2
        · rw [dif_pos hkn, if_neg hb] at hk
          obtain ⟨j1, j2, hne, h1, h2, s1, s2⟩ := ih (by omega)
          exact ⟨j1, j2, hne, Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, s1, s2⟩
      · rw [dif_neg hkn] at hk
        obtain ⟨j1, j2, hne, h1, h2, s1, s2⟩ := ih (by omega)
        exact ⟨j1, j2, hne, Nat.lt_succ_of_lt h1, Nat.lt_succ_of_lt h2, s1, s2⟩
  obtain ⟨j1, j2, hne, _, _, s1, s2⟩ := strong n h
  exact ⟨j1, j2, hne, s1, s2⟩

/-- Row overlap at least two is equivalent to two distinct shared columns. -/
theorem rowOverlap_ge_two_iff {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) :
    2 ≤ rowOverlap H i1 i2 ↔
      ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ shared H i1 i2 j1 ∧ shared H i1 i2 j2 := by
  constructor
  · exact overlap_two_shared H i1 i2
  · intro h
    obtain ⟨j1, j2, hne, s1, s2⟩ := h
    exact two_shared_overlap H i1 i2 hne s1 s2

/-- **C₄-free criterion.** The Tanner graph has no 4-cycle if and only if no two
distinct rows share two or more `true` entries. -/
theorem c4Free_iff_no_rows_share_two {m n : Nat} (H : Fin m → Fin n → Bool) :
    C4Free H ↔ ¬ RowsShareTwo H := by
  constructor
  · intro h hs
    apply h
    obtain ⟨i1, i2, hi, j1, j2, hj, a, b, c, d⟩ := hs
    exact ⟨i1, i2, j1, j2, hi, hj, a, c, b, d⟩
  · intro h hc
    apply h
    obtain ⟨i1, i2, j1, j2, hi, hj, a, b, c, d⟩ := hc
    exact ⟨i1, i2, hi, j1, j2, hj, a, c, b, d⟩

/-- The same criterion stated with the quantifiers written out. -/
theorem c4Free_iff_forall_rows {m n : Nat} (H : Fin m → Fin n → Bool) :
    C4Free H ↔
      ∀ i1 i2 : Fin m, i1 ≠ i2 →
        ¬ ∃ j1 j2 : Fin n, j1 ≠ j2 ∧
          H i1 j1 = true ∧ H i2 j1 = true ∧ H i1 j2 = true ∧ H i2 j2 = true := by
  rw [c4Free_iff_no_rows_share_two]
  constructor
  · intro h i1 i2 hi ⟨j1, j2, hj, a, b, c, d⟩
    exact h ⟨i1, i2, hi, j1, j2, hj, a, b, c, d⟩
  · intro h ⟨i1, i2, hi, j1, j2, hj, a, b, c, d⟩
    exact h i1 i2 hi ⟨j1, j2, hj, a, b, c, d⟩

/-- **Cardinality form.** The Tanner graph is C₄-free if and only if every pair of
distinct rows has row-overlap cardinality at most one. -/
theorem c4Free_iff_rowOverlap_le_one {m n : Nat} (H : Fin m → Fin n → Bool) :
    C4Free H ↔ ∀ i1 i2 : Fin m, i1 ≠ i2 → rowOverlap H i1 i2 ≤ 1 := by
  rw [c4Free_iff_forall_rows]
  constructor
  · intro h i1 i2 hi
    by_cases hle : rowOverlap H i1 i2 ≤ 1
    · exact hle
    · have h2 : 2 ≤ rowOverlap H i1 i2 := by omega
      obtain ⟨j1, j2, hne, s1, s2⟩ := (rowOverlap_ge_two_iff H i1 i2).mp h2
      exact absurd ⟨j1, j2, hne, s1.1, s1.2, s2.1, s2.2⟩ (h i1 i2 hi)
  · intro h i1 i2 hi ⟨j1, j2, hne, a, b, c, d⟩
    have h2 : 2 ≤ rowOverlap H i1 i2 :=
      two_shared_overlap H i1 i2 hne ⟨a, b⟩ ⟨c, d⟩
    have := h i1 i2 hi
    omega

/-! ## Cycles and girth -/

/-- The node at cyclic position `k` of a nonempty list. -/
def cycGet {m n : Nat} (xs : List (TannerNode m n)) (h : 0 < xs.length) (k : Nat) :
    TannerNode m n :=
  xs.get ⟨k % xs.length, Nat.mod_lt k h⟩

/-- A simple cycle: a nodup list of length at least 3 whose consecutive nodes,
including the last and the first, are adjacent. -/
def IsTannerCycle {m n : Nat} (H : Fin m → Fin n → Bool) (xs : List (TannerNode m n)) : Prop :=
  ∃ h : 0 < xs.length, 3 ≤ xs.length ∧ xs.Nodup ∧
    ∀ k, k < xs.length → tannerAdj H (cycGet xs h k) (cycGet xs h (k + 1))

theorem cycGet_of_lt {m n : Nat} (xs : List (TannerNode m n)) (h : 0 < xs.length) (k : Nat)
    (hk : k < xs.length) : cycGet xs h k = xs.get ⟨k, hk⟩ := by
  unfold cycGet
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt hk)

theorem cycGet_length {m n : Nat} (xs : List (TannerNode m n)) (h : 0 < xs.length) :
    cycGet xs h xs.length = cycGet xs h 0 := by
  unfold cycGet
  congr 1
  apply Fin.ext
  simp [Nat.mod_self, Nat.zero_mod]

/-- Along a cycle the side of the bipartition flips at every step. -/
theorem cycle_side_flip {m n : Nat} {H : Fin m → Fin n → Bool} {xs : List (TannerNode m n)}
    (hc : IsTannerCycle H xs) :
    ∃ h : 0 < xs.length, ∀ k, k < xs.length →
      isCheck (cycGet xs h (k + 1)) = !isCheck (cycGet xs h k) := by
  obtain ⟨h, _, _, hadj⟩ := hc
  refine ⟨h, ?_⟩
  intro k hk
  have := tanner_bipartite H _ _ (hadj k hk)
  cases h1 : isCheck (cycGet xs h k) <;> cases h2 : isCheck (cycGet xs h (k + 1)) <;> simp_all

/-- The side at position `k` is the starting side, flipped `k` times. -/
theorem cycle_side_at {m n : Nat} {H : Fin m → Fin n → Bool} {xs : List (TannerNode m n)}
    (h : 0 < xs.length)
    (hflip : ∀ k, k < xs.length → isCheck (cycGet xs h (k + 1)) = !isCheck (cycGet xs h k)) :
    ∀ k, k ≤ xs.length →
      isCheck (cycGet xs h k) = (if k % 2 = 0 then isCheck (cycGet xs h 0) else !isCheck (cycGet xs h 0)) := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    have hk' : k < xs.length := Nat.lt_of_succ_le hk
    have hprev := ih (Nat.le_of_lt hk')
    rw [hflip k hk', hprev]
    by_cases he : k % 2 = 0
    · have : (k + 1) % 2 ≠ 0 := by omega
      simp [he, this]
    · have : (k + 1) % 2 = 0 := by omega
      simp [he, this]

/-- Every cycle of the Tanner graph has even length. -/
theorem tanner_cycle_even {m n : Nat} {H : Fin m → Fin n → Bool} {xs : List (TannerNode m n)}
    (hc : IsTannerCycle H xs) : xs.length % 2 = 0 := by
  obtain ⟨h, hflip⟩ := cycle_side_flip hc
  have hlen := cycle_side_at (H := H) h hflip xs.length (Nat.le_refl _)
  rw [cycGet_length] at hlen
  by_cases he : xs.length % 2 = 0
  · exact he
  · rw [if_neg he] at hlen
    cases hs : isCheck (cycGet xs h 0) <;> simp [hs] at hlen

/-- Distinct positions of a nodup list carry distinct entries. -/
theorem nodup_get_ne {α : Type} {xs : List α} (hnd : xs.Nodup) {a b : Nat}
    (ha : a < xs.length) (hb : b < xs.length) (hab : a ≠ b) :
    xs.get ⟨a, ha⟩ ≠ xs.get ⟨b, hb⟩ := by
  intro e
  exact hab ((List.getElem_inj hnd).mp e)

theorem check_ne_var {m n : Nat} (i : Fin m) (j : Fin n) :
    (TannerNode.check i : TannerNode m n) ≠ TannerNode.var j := by
  intro h; cases h

theorem var_ne_check {m n : Nat} (j : Fin n) (i : Fin m) :
    (TannerNode.var j : TannerNode m n) ≠ TannerNode.check i := by
  intro h; cases h

/-- The four cyclic positions of a length-4 list. -/
theorem length_four_positions {α : Type} {xs : List α} (h4 : xs.length = 4) :
    0 < xs.length ∧ 1 < xs.length ∧ 2 < xs.length ∧ 3 < xs.length := by
  omega

/-- **A 4-cycle of the Tanner graph is a pair of rows and a pair of columns.**
Every simple cycle of length 4 yields two distinct checks and two distinct variables
with all four incidences. -/
theorem four_cycle_gives_tanner_four_cycle {m n : Nat} {H : Fin m → Fin n → Bool}
    {xs : List (TannerNode m n)} (hc : IsTannerCycle H xs) (h4 : xs.length = 4) :
    HasTannerFourCycle H := by
  obtain ⟨hpos, _, hnd, hadj⟩ := hc
  have p0 : 0 < xs.length := by omega
  have p1 : 1 < xs.length := by omega
  have p2 : 2 < xs.length := by omega
  have p3 : 3 < xs.length := by omega
  let x0 := xs.get ⟨0, p0⟩
  let x1 := xs.get ⟨1, p1⟩
  let x2 := xs.get ⟨2, p2⟩
  let x3 := xs.get ⟨3, p3⟩
  have e0 : cycGet xs hpos 0 = x0 := cycGet_of_lt xs hpos 0 p0
  have e1 : cycGet xs hpos 1 = x1 := cycGet_of_lt xs hpos 1 p1
  have e2 : cycGet xs hpos 2 = x2 := cycGet_of_lt xs hpos 2 p2
  have e3 : cycGet xs hpos 3 = x3 := cycGet_of_lt xs hpos 3 p3
  have e4 : cycGet xs hpos 4 = x0 := by
    have : cycGet xs hpos 4 = cycGet xs hpos xs.length := by rw [h4]
    rw [this, cycGet_length]
    exact e0
  have a01 : tannerAdj H x0 x1 := by have := hadj 0 p0; rw [e0, e1] at this; exact this
  have a12 : tannerAdj H x1 x2 := by have := hadj 1 p1; rw [e1, e2] at this; exact this
  have a23 : tannerAdj H x2 x3 := by have := hadj 2 p2; rw [e2, e3] at this; exact this
  have a30 : tannerAdj H x3 x0 := by have := hadj 3 p3; rw [e3, e4] at this; exact this
  have d02 : x0 ≠ x2 := nodup_get_ne hnd p0 p2 (by decide)
  have d13 : x1 ≠ x3 := nodup_get_ne hnd p1 p3 (by decide)
  cases hx0 : x0 with
  | check i1 =>
    cases hx1 : x1 with
    | check i =>
      rw [hx0, hx1] at a01; exact absurd a01 (by simp [tannerAdj])
    | var j1 =>
      cases hx2 : x2 with
      | var j =>
        rw [hx1, hx2] at a12; exact absurd a12 (by simp [tannerAdj])
      | check i2 =>
        cases hx3 : x3 with
        | check i =>
          rw [hx2, hx3] at a23; exact absurd a23 (by simp [tannerAdj])
        | var j2 =>
          rw [hx0, hx2] at d02
          rw [hx1, hx3] at d13
          rw [hx0, hx1] at a01
          rw [hx1, hx2] at a12
          rw [hx2, hx3] at a23
          rw [hx3, hx0] at a30
          refine ⟨i1, i2, j1, j2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e; exact d02 (by rw [e])
          · intro e; exact d13 (by rw [e])
          · simpa [tannerAdj] using a01
          · simpa [tannerAdj] using a30
          · simpa [tannerAdj] using a12
          · simpa [tannerAdj] using a23
  | var j1 =>
    cases hx1 : x1 with
    | var j =>
      rw [hx0, hx1] at a01; exact absurd a01 (by simp [tannerAdj])
    | check i1 =>
      cases hx2 : x2 with
      | check i =>
        rw [hx1, hx2] at a12; exact absurd a12 (by simp [tannerAdj])
      | var j2 =>
        cases hx3 : x3 with
        | var j =>
          rw [hx2, hx3] at a23; exact absurd a23 (by simp [tannerAdj])
        | check i2 =>
          rw [hx0, hx2] at d02
          rw [hx1, hx3] at d13
          rw [hx0, hx1] at a01
          rw [hx1, hx2] at a12
          rw [hx2, hx3] at a23
          rw [hx3, hx0] at a30
          refine ⟨i1, i2, j1, j2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro e; exact d13 (by rw [e])
          · intro e; exact d02 (by rw [e])
          · simpa [tannerAdj] using a01
          · simpa [tannerAdj] using a12
          · simpa [tannerAdj] using a30
          · simpa [tannerAdj] using a23

/-- **Girth.** If the Tanner graph is C₄-free, every simple cycle has length at least 6.
The graph is bipartite, so every cycle has even length; the only even length that is at
least 3 and less than 6 is 4, and a cycle of length 4 is excluded by the C₄-free hypothesis. -/
theorem c4Free_cycle_length_ge_six {m n : Nat} {H : Fin m → Fin n → Bool}
    (hfree : C4Free H) {xs : List (TannerNode m n)} (hc : IsTannerCycle H xs) :
    6 ≤ xs.length := by
  have h3 : 3 ≤ xs.length := hc.choose_spec.1
  have heven := tanner_cycle_even hc
  by_cases h6 : 6 ≤ xs.length
  · exact h6
  · have h4 : xs.length = 4 := by omega
    exact absurd (four_cycle_gives_tanner_four_cycle hc h4) hfree

/-- Conversely, a Tanner 4-cycle gives a simple cycle of length 4, so the length bound
characterizes the C₄-free condition. -/
theorem tanner_four_cycle_gives_cycle {m n : Nat} {H : Fin m → Fin n → Bool}
    (h : HasTannerFourCycle H) :
    ∃ xs : List (TannerNode m n), IsTannerCycle H xs ∧ xs.length = 4 := by
  obtain ⟨i1, i2, j1, j2, hi, hj, a, b, c, d⟩ := h
  let xs : List (TannerNode m n) :=
    [TannerNode.check i1, TannerNode.var j1, TannerNode.check i2, TannerNode.var j2]
  refine ⟨xs, ?_, rfl⟩
  have hlen : xs.length = 4 := rfl
  have hpos : 0 < xs.length := by omega
  refine ⟨hpos, by omega, ?_, ?_⟩
  · -- nodup
    have c12 : (TannerNode.check i1 : TannerNode m n) ≠ TannerNode.check i2 := by
      intro e; cases e; exact hi rfl
    have v12 : (TannerNode.var j1 : TannerNode m n) ≠ TannerNode.var j2 := by
      intro e; cases e; exact hj rfl
    simp [xs, List.nodup_cons, c12, v12, check_ne_var, var_ne_check]
  · intro k hk
    have hk4 : k < 4 := hlen ▸ hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · have g0 : cycGet xs hpos 0 = TannerNode.check i1 := rfl
      have g1 : cycGet xs hpos 1 = TannerNode.var j1 := rfl
      rw [g0, g1]; simpa [tannerAdj] using a
    · have g1 : cycGet xs hpos 1 = TannerNode.var j1 := rfl
      have g2 : cycGet xs hpos 2 = TannerNode.check i2 := rfl
      rw [g1, g2]; simpa [tannerAdj] using c
    · have g2 : cycGet xs hpos 2 = TannerNode.check i2 := rfl
      have g3 : cycGet xs hpos 3 = TannerNode.var j2 := rfl
      rw [g2, g3]; simpa [tannerAdj] using d
    · have g3 : cycGet xs hpos 3 = TannerNode.var j2 := rfl
      have g4 : cycGet xs hpos 4 = TannerNode.check i1 := by
        have hlen4 : cycGet xs hpos 4 = cycGet xs hpos xs.length := by rw [hlen]
        rw [hlen4, cycGet_length]
        rfl
      rw [g3, g4]; simpa [tannerAdj] using b

/-- C₄-freeness is equivalent to every simple cycle having length at least 6. -/
theorem c4Free_iff_girth_ge_six {m n : Nat} (H : Fin m → Fin n → Bool) :
    C4Free H ↔ ∀ xs : List (TannerNode m n), IsTannerCycle H xs → 6 ≤ xs.length := by
  constructor
  · intro h xs hc; exact c4Free_cycle_length_ge_six h hc
  · intro h hcyc
    obtain ⟨xs, hc, h4⟩ := tanner_four_cycle_gives_cycle hcyc
    have := h xs hc
    omega

end Gray4Cycle
