/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Gray4Cycle

/-!
# Truth Gate semantics

`formal_claim` is the conjunction of the five theorems proved in `Gray4Cycle/`.
`paper_claim` is an independent transcription of the Main Theorem of `paper/main.tex`,
written from the English with its own predicates. `intended_correspondence` proves
the two equivalent.
-/

namespace Gray4Cycle.Semantics

open Gray4Cycle

/-! ## Formal claim: the conjunction of the development theorems -/

/-- Clause 1 as proved in `Gray4Cycle/Hypercube.lean`. -/
def formal_hypercube : Prop :=
  hamming2 0 3 = 2 ∧
  ¬ adj2 0 3 ∧
  IsFourCycle2 0 1 3 2 ∧
  (∀ a b c d : Fin 4, IsFourCycle2 a b c d → DihedralImage a b c d) ∧
  (∀ (n : Nat) (i j : Fin n), i ≠ j → ∀ v : Fin n → Bool,
      (∀ x y : Fin 4, faceVertex i j v x = faceVertex i j v y → x = y) ∧
      (∀ x : Fin 4, OnFace i j v (faceVertex i j v x)) ∧
      (∀ w, OnFace i j v w → ∃ x : Fin 4, faceVertex i j v x = w) ∧
      (∀ x y : Fin 4, adj2 x y ↔ adjN (faceVertex i j v x) (faceVertex i j v y)) ∧
      faceVertex i j v 0 = v ∧
      faceVertex i j v 1 = flip i v ∧
      faceVertex i j v 3 = flip i (flip j v) ∧
      faceVertex i j v 2 = flip j v)

/-- Clause 2 as proved in `Gray4Cycle/KleinV4.lean`. -/
def formal_klein : Prop :=
  (encode cayley0 = 0 ∧ encode cayley1 = 1 ∧ encode cayley2 = 3 ∧
    encode cayley3 = 2 ∧ encode cayley4 = 0) ∧
  ((∀ x, sigmaInv (sigma x) = x) ∧ (∀ x, sigma (sigmaInv x) = x) ∧
    (∀ x y : Fin 4, sigma x = sigma y → x = y) ∧ (∀ y : Fin 4, ∃ x : Fin 4, sigma x = y)) ∧
  ((∀ x : Fin 4, sigmaPow 4 x = x) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 3 → ¬ ∀ x : Fin 4, sigmaPow k x = x)) ∧
  (sigma (encode cayley0) = encode cayley1 ∧
    sigma (encode cayley1) = encode cayley2 ∧
    sigma (encode cayley2) = encode cayley3 ∧
    sigma (encode cayley3) = encode cayley0)

/-- Clause 3 as proved in `Gray4Cycle/Parity.lean`. -/
def formal_parity : Prop :=
  (∀ x y : Fin 4, adj2 x y → parity x ≠ parity y) ∧
  (∀ x y : Fin 4, parity x = false → parity y = true → adj2 x y) ∧
  (∀ a b c d : Fin 4, IsFourCycle2 a b c d →
      parity a = parity c ∧ parity b = parity d ∧ parity a ≠ parity b)

/-- Clause 4 as proved in `Gray4Cycle/DiscreteCurl.lean`. -/
def formal_curl : Prop :=
  (∀ f : Fin 4 → Int, curl (dgrad f) = 0) ∧
  (∀ (n : Nat) (i j : Fin n) (v : Fin n → Bool) (f : (Fin n → Bool) → Int),
      faceCurl i j v (dgradN f) = 0) ∧
  (∀ ω : Fin 4 → Fin 4 → Int, Antisym ω → (IsEdgeGradient ω ↔ curl ω = 0))

/-- Clause 5 as proved in `Gray4Cycle/TannerLDPC.lean`. -/
def formal_tanner : Prop :=
  (∀ (m n : Nat) (H : Fin m → Fin n → Bool), C4Free H ↔ ¬ RowsShareTwo H) ∧
  (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      C4Free H ↔ ∀ i1 i2 : Fin m, i1 ≠ i2 → rowOverlap H i1 i2 ≤ 1) ∧
  (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ a b, tannerAdj H a b → isCheck a ≠ isCheck b) ∧
  (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ xs : List (TannerNode m n), IsTannerCycle H xs → xs.length % 2 = 0) ∧
  (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      C4Free H → ∀ xs : List (TannerNode m n), IsTannerCycle H xs → 6 ≤ xs.length)

/-- The formal claim: conjunction of the five development theorems. -/
def formal_claim : Prop :=
  formal_hypercube ∧ formal_klein ∧ formal_parity ∧ formal_curl ∧ formal_tanner

theorem formal_claim_proved : formal_claim :=
  ⟨⟨hamming_zero_three, not_adj_zero_three, gray_is_four_cycle,
     four_cycle_unique_up_to_dihedral, fun _ _ _ hij v => two_face_iso_Q2 hij v⟩,
   ⟨cayley_trace, sigma_bijective, sigma_order_four, sigma_matches_cayley⟩,
   ⟨adj_flips_parity, even_adj_odd, four_cycle_parity_alternates⟩,
   ⟨curl_dgrad, fun _ i j v f => faceCurl_dgradN i j v f, edge_gradient_iff_curl_zero⟩,
   ⟨fun _ _ H => c4Free_iff_no_rows_share_two H,
    fun _ _ H => c4Free_iff_rowOverlap_le_one H,
    fun _ _ H => tanner_bipartite H,
    fun _ _ _ _ hc => tanner_cycle_even hc,
    fun _ _ _ hfree _ hc => c4Free_cycle_length_ge_six hfree hc⟩⟩

/-! ## Paper transcription

The predicates below are written from the English of the Main Theorem. They do not
refer to `formal_claim`.
-/

-- BEGIN PAPER TRANSCRIPTION

/-- "two vertices adjacent when their binary representations differ in exactly one bit",
expressed by comparing the two bits separately. -/
def paperAdjacent (x y : Fin 4) : Prop :=
  (x.val.testBit 0 ≠ y.val.testBit 0 ∧ x.val.testBit 1 = y.val.testBit 1) ∨
  (x.val.testBit 0 = y.val.testBit 0 ∧ x.val.testBit 1 ≠ y.val.testBit 1)

/-- "differ in two bits". -/
def paperDifferInTwoBits (x y : Fin 4) : Prop :=
  x.val.testBit 0 ≠ y.val.testBit 0 ∧ x.val.testBit 1 ≠ y.val.testBit 1

/-- A 4-cycle written as the closed list `[a, b, c, d, a]`. -/
def paperClosedWalk (a b c d : Fin 4) : List (Fin 4) := [a, b, c, d, a]

/-- "a 4-cycle": the four listed vertices are pairwise distinct and each consecutive
pair of the closed walk, read from the list, is adjacent. -/
def paperFourCycle (a b c d : Fin 4) : Prop :=
  [a, b, c, d].Nodup ∧
  paperAdjacent ((paperClosedWalk a b c d).getD 0 0) ((paperClosedWalk a b c d).getD 1 0) ∧
  paperAdjacent ((paperClosedWalk a b c d).getD 1 0) ((paperClosedWalk a b c d).getD 2 0) ∧
  paperAdjacent ((paperClosedWalk a b c d).getD 2 0) ((paperClosedWalk a b c d).getD 3 0) ∧
  paperAdjacent ((paperClosedWalk a b c d).getD 3 0) ((paperClosedWalk a b c d).getD 4 0)

/-- Cyclic shift of a 4-tuple by `k` positions. -/
def paperShift (k : Nat) (t : Fin 4 × Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 × Fin 4 :=
  let l := [t.1, t.2.1, t.2.2.1, t.2.2.2]
  let r := l.drop (k % 4) ++ l.take (k % 4)
  (r.getD 0 0, r.getD 1 0, r.getD 2 0, r.getD 3 0)

/-- "obtained from (0,1,3,2) by a cyclic shift or by a cyclic shift of the reversed tuple (0,2,3,1)". -/
def paperDihedral (a b c d : Fin 4) : Prop :=
  ∃ k : Nat, k < 4 ∧
    ((a, b, c, d) = paperShift k (0, 1, 3, 2) ∨ (a, b, c, d) = paperShift k (0, 2, 3, 1))

/-- "flipping" coordinate `i`: the value at `i` is negated and every other value is kept. -/
def paperFlip {n : Nat} (i : Fin n) (v : Fin n → Bool) : Fin n → Bool :=
  fun k => Bool.xor (v k) (decide (k = i))

/-- "differ in exactly one coordinate". -/
def paperAdjacentN {n : Nat} (u w : Fin n → Bool) : Prop :=
  ∃ i : Fin n, (∀ k, k ≠ i → u k = w k) ∧ u i ≠ w i

/-- The four vertices "obtained from v by flipping neither, only i, only j, or both". -/
def paperFaceMember {n : Nat} (i j : Fin n) (v w : Fin n → Bool) : Prop :=
  w = v ∨ w = paperFlip i v ∨ w = paperFlip j v ∨ w = paperFlip i (paperFlip j v)

/-- The labelling that sends 0, 1, 2, 3 to those four vertices, as a list lookup. -/
def paperFaceLabel {n : Nat} (i j : Fin n) (v : Fin n → Bool) (x : Fin 4) : Fin n → Bool :=
  [v, paperFlip i v, paperFlip j v, paperFlip i (paperFlip j v)].getD x.val v

/-- Componentwise exclusive-or on pairs of bits. -/
def paperXor (x y : Bool × Bool) : Bool × Bool := (Bool.xor x.1 y.1, Bool.xor x.2 y.2)

/-- The encoding "(0,0)↦ 0, (0,1)↦ 1, (1,0)↦ 2, (1,1)↦ 3", by binary place value. -/
def paperEncode (x : Bool × Bool) : Fin 4 :=
  ⟨(if x.1 then 2 else 0) + (if x.2 then 1 else 0), by
    cases x.1 <;> cases x.2 <;> decide⟩

/-- The alternating Cayley walk, as a list of five group elements. -/
def paperCayleyWalk : List (Bool × Bool) :=
  let p0 : Bool × Bool := (false, false)
  let p1 := paperXor p0 (false, true)
  let p2 := paperXor p1 (true, false)
  let p3 := paperXor p2 (false, true)
  let p4 := paperXor p3 (true, false)
  [p0, p1, p2, p3, p4]

/-- "The permutation ... sending 0↦ 1, 1↦ 3, 3↦ 2, and 2↦ 0", as a lookup table. -/
def paperSigma (x : Fin 4) : Fin 4 := [1, 3, 0, 2].getD x.val 0

def paperSigmaPow : Nat → Fin 4 → Fin 4
  | 0, x => x
  | k + 1, x => paperSigma (paperSigmaPow k x)

/-- "Call 0 and 3 even and call 1 and 2 odd." `false` is even. -/
def paperParity (x : Fin 4) : Bool := decide (x = 1 ∨ x = 2)

/-- Signed circulation written as a sum over the four directed edges of the closed walk. -/
def paperCirculation (ω : Fin 4 → Fin 4 → Int) : Int :=
  let edges : List (Fin 4 × Fin 4) := [(0, 1), (1, 3), (3, 2), (2, 0)]
  (edges.map (fun e => ω e.1 e.2)).foldl (· + ·) 0

/-- Circulation of the gradient around the boundary of a 2-face of Qₙ. -/
def paperFaceCirculation {n : Nat} (i j : Fin n) (v : Fin n → Bool)
    (f : (Fin n → Bool) → Int) : Int :=
  (f (paperFlip i v) - f v) +
  (f (paperFlip i (paperFlip j v)) - f (paperFlip i v)) +
  (f (paperFlip j v) - f (paperFlip i (paperFlip j v))) +
  (f v - f (paperFlip j v))

/-- A Tanner 4-cycle described by its two checks and two variables. -/
def paperTannerFourCycle {m n : Nat} (H : Fin m → Fin n → Bool) : Prop :=
  ∃ i1 i2 : Fin m, ∃ j1 j2 : Fin n,
    i1 ≠ i2 ∧ j1 ≠ j2 ∧
      [H i1 j1, H i1 j2, H i2 j1, H i2 j2].all (· = true) = true

/-- "no two distinct rows of H have 1 in two or more common columns". -/
def paperNoTwoRowsShareTwo {m n : Nat} (H : Fin m → Fin n → Bool) : Prop :=
  ∀ i1 i2 : Fin m, i1 ≠ i2 →
    ∀ j1 j2 : Fin n, j1 ≠ j2 →
      ¬ (H i1 j1 = true ∧ H i2 j1 = true ∧ H i1 j2 = true ∧ H i2 j2 = true)

/-- Overlap cardinality, counted by filtering the list of columns. -/
def paperOverlap {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) : Nat :=
  ((List.finRange n).filter (fun j => H i1 j && H i2 j)).length

/-- Nodes of the Tanner graph, paper side. -/
inductive PaperNode (m n : Nat) where
  | chk : Fin m → PaperNode m n
  | vr : Fin n → PaperNode m n
  deriving DecidableEq

def paperTannerAdj {m n : Nat} (H : Fin m → Fin n → Bool) : PaperNode m n → PaperNode m n → Prop
  | .chk i, .vr j => H i j = true
  | .vr j, .chk i => H i j = true
  | _, _ => False

def paperSide {m n : Nat} : PaperNode m n → Bool
  | .chk _ => true
  | .vr _ => false

/-- A simple cycle: distinct nodes, length at least 3, consecutive nodes adjacent cyclically.
The cyclic successor is read with optional indexing, so no default node is required. -/
def paperCycle {m n : Nat} (H : Fin m → Fin n → Bool) (xs : List (PaperNode m n)) : Prop :=
  3 ≤ xs.length ∧ xs.Nodup ∧
    ∀ k, k < xs.length →
      match xs[k]?, xs[(k + 1) % xs.length]? with
      | some x, some y => paperTannerAdj H x y
      | _, _ => False

/--
Paper claim, the independent transcription of the Main Theorem.

Source: `paper/main.tex`, Section 2, Theorem 2.1 (Main Theorem).
SHA-256 of `paper/main.tex`: `79ab77fd8d8e4f52ce7a5182b4fc9a3bf9eb1407e3ca49003bf16e8b49073ded`

Verbatim English quote:

The following five statements hold.

(1) On the vertex set $\{0,1,2,3\}$, declare two vertices adjacent when their binary representations differ in exactly one bit. Then $0$ and $3$ differ in two bits, hence are not adjacent. The walk $0\to 1\to 3\to 2\to 0$ is a $4$-cycle, and every $4$-cycle on this graph is obtained from $(0,1,3,2)$ by a cyclic shift or by a cyclic shift of the reversed tuple $(0,2,3,1)$. For every $n$, every pair of distinct coordinates $i\neq j$, and every base vertex $v$, the four vertices obtained from $v$ by flipping neither, only $i$, only $j$, or both $i$ and $j$, induce a subgraph isomorphic to this square, and the isomorphism carries $0\to 1\to 3\to 2\to 0$ to the boundary walk of that $2$-face.

(2) Let $V_4=\{0,1\}^2$ with componentwise exclusive-or, and encode $(0,0)\mapsto 0$, $(0,1)\mapsto 1$, $(1,0)\mapsto 2$, $(1,1)\mapsto 3$. Starting at $(0,0)$ and alternately adding the generators $(0,1)$ and $(1,0)$ produces the encoded walk $0\to 1\to 3\to 2\to 0$. The permutation of $\{0,1,2,3\}$ sending $0\mapsto 1$, $1\mapsto 3$, $3\mapsto 2$, and $2\mapsto 0$ is a bijection of order exactly $4$, and it advances the encoded Cayley walk by one step.

(3) Call $0$ and $3$ even and call $1$ and $2$ odd. Every edge of the square joins an even vertex to an odd vertex, and every even vertex is adjacent to every odd vertex. Consequently, in every $4$-cycle $(a,b,c,d)$ the parities strictly alternate.

(4) For an integer-valued function $f$ on the square, set $df(u,v)=f(v)-f(u)$. The signed circulation $df(0,1)+df(1,3)+df(3,2)+df(2,0)$ is zero. The same vanishing holds for the signed circulation of $df$ around every $2$-face of every hypercube $Q_n$. Conversely, an antisymmetric integer assignment to ordered pairs of vertices of the square agrees on every edge with $df$ for some $f$ if and only if its signed circulation around $0\to 1\to 3\to 2\to 0$ is zero.

(5) For a binary matrix $H$, join check $i$ to variable $j$ precisely when $H_{ij}=1$. The resulting bipartite Tanner graph has no $4$-cycle if and only if no two distinct rows of $H$ have $1$ in two or more common columns. Equivalently, every pair of distinct rows has at most one common column in which both entries are $1$. Moreover the Tanner graph is bipartite, so it has no odd cycle; hence, if it has no $4$-cycle, every cycle has length at least $6$.
-/
def paper_claim : Prop :=
  -- (1)
  (paperDifferInTwoBits 0 3 ∧ ¬ paperAdjacent 0 3 ∧
    paperFourCycle 0 1 3 2 ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d → paperDihedral a b c d) ∧
    (∀ (n : Nat) (i j : Fin n), i ≠ j → ∀ v : Fin n → Bool,
      (∀ x y : Fin 4, paperFaceLabel i j v x = paperFaceLabel i j v y → x = y) ∧
      (∀ x, paperFaceMember i j v (paperFaceLabel i j v x)) ∧
      (∀ w, paperFaceMember i j v w → ∃ x, paperFaceLabel i j v x = w) ∧
      (∀ x y : Fin 4, paperAdjacent x y ↔
        paperAdjacentN (paperFaceLabel i j v x) (paperFaceLabel i j v y)) ∧
      paperFaceLabel i j v 0 = v ∧
      paperFaceLabel i j v 1 = paperFlip i v ∧
      paperFaceLabel i j v 3 = paperFlip i (paperFlip j v) ∧
      paperFaceLabel i j v 2 = paperFlip j v ∧
      paperAdjacentN (paperFaceLabel i j v 0) (paperFaceLabel i j v 1) ∧
      paperAdjacentN (paperFaceLabel i j v 1) (paperFaceLabel i j v 3) ∧
      paperAdjacentN (paperFaceLabel i j v 3) (paperFaceLabel i j v 2) ∧
      paperAdjacentN (paperFaceLabel i j v 2) (paperFaceLabel i j v 0))) ∧
  -- (2)
  ((paperCayleyWalk.map paperEncode) = [0, 1, 3, 2, 0] ∧
    (∀ y : Fin 4, ∃ x : Fin 4, paperSigma x = y) ∧
    (∀ x y : Fin 4, paperSigma x = paperSigma y → x = y) ∧
    (∀ x, paperSigmaPow 4 x = x) ∧
    (∀ k : Nat, k = 1 ∨ k = 2 ∨ k = 3 → ¬ ∀ x, paperSigmaPow k x = x) ∧
    (paperCayleyWalk.map paperEncode).getD 1 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 0 0) ∧
    (paperCayleyWalk.map paperEncode).getD 2 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 1 0) ∧
    (paperCayleyWalk.map paperEncode).getD 3 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 2 0) ∧
    (paperCayleyWalk.map paperEncode).getD 4 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 3 0)) ∧
  -- (3)
  ((∀ x : Fin 4, paperParity x = false ↔ (x = 0 ∨ x = 3)) ∧
    (∀ x : Fin 4, paperParity x = true ↔ (x = 1 ∨ x = 2)) ∧
    (∀ x y : Fin 4, paperAdjacent x y → paperParity x ≠ paperParity y) ∧
    (∀ x y : Fin 4, paperParity x = false → paperParity y = true → paperAdjacent x y) ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d →
      paperParity a = paperParity c ∧ paperParity b = paperParity d ∧ paperParity a ≠ paperParity b)) ∧
  -- (4)
  ((∀ f : Fin 4 → Int, paperCirculation (fun u v => f v - f u) = 0) ∧
    (∀ (n : Nat) (i j : Fin n) (v : Fin n → Bool) (f : (Fin n → Bool) → Int),
      paperFaceCirculation i j v f = 0) ∧
    (∀ ω : Fin 4 → Fin 4 → Int, (∀ u v, ω u v = - ω v u) →
      ((∃ f : Fin 4 → Int, ∀ u v : Fin 4, paperAdjacent u v → ω u v = f v - f u) ↔
        paperCirculation ω = 0))) ∧
  -- (5)
  ((∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ paperNoTwoRowsShareTwo H) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ ∀ i1 i2 : Fin m, i1 ≠ i2 → paperOverlap H i1 i2 ≤ 1) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ a b, paperTannerAdj H a b → paperSide a ≠ paperSide b) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ xs, paperCycle H xs → xs.length % 2 = 0) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) → ∀ xs, paperCycle H xs → 6 ≤ xs.length))

-- END PAPER TRANSCRIPTION

/-! ## Bridge lemmas -/

theorem flip_eq_paperFlip {n : Nat} (i : Fin n) (v : Fin n → Bool) :
    flip i v = paperFlip i v := by
  funext k
  unfold flip paperFlip
  by_cases h : k = i
  · subst h; cases v k <;> simp
  · simp [h]

instance (x y : Fin 4) : Decidable (paperAdjacent x y) :=
  inferInstanceAs (Decidable (_ ∨ _))

instance (x y : Fin 4) : Decidable (paperDifferInTwoBits x y) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem adj2_iff_paperAdjacent : ∀ x y : Fin 4, adj2 x y ↔ paperAdjacent x y := by
  decide

theorem hamming_two_iff_paper : ∀ x y : Fin 4, hamming2 x y = 2 ↔ paperDifferInTwoBits x y := by
  decide

theorem nodup_four_iff : ∀ a b c d : Fin 4,
    [a, b, c, d].Nodup ↔ (a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) := by
  decide

theorem fourCycle_iff_paper : ∀ a b c d : Fin 4, IsFourCycle2 a b c d ↔ paperFourCycle a b c d := by
  intro a b c d
  have hn := nodup_four_iff a b c d
  have e0 := adj2_iff_paperAdjacent a b
  have e1 := adj2_iff_paperAdjacent b c
  have e2 := adj2_iff_paperAdjacent c d
  have e3 := adj2_iff_paperAdjacent d a
  unfold IsFourCycle2 paperFourCycle paperClosedWalk
  simp only [List.getD]
  constructor
  · intro h
    exact ⟨hn.mpr ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩,
      e0.mp h.2.2.2.2.2.2.1, e1.mp h.2.2.2.2.2.2.2.1,
      e2.mp h.2.2.2.2.2.2.2.2.1, e3.mp h.2.2.2.2.2.2.2.2.2⟩
  · intro h
    have hd := hn.mp h.1
    exact ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2,
      e0.mpr h.2.1, e1.mpr h.2.2.1, e2.mpr h.2.2.2.1, e3.mpr h.2.2.2.2⟩

theorem dihedral_iff_paper : ∀ a b c d : Fin 4, DihedralImage a b c d ↔ paperDihedral a b c d := by
  intro a b c d
  constructor
  · intro h
    rcases h with h | h | h | h | h | h | h | h
    · exact ⟨0, by decide, Or.inl (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨1, by decide, Or.inl (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨2, by decide, Or.inl (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨3, by decide, Or.inl (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨0, by decide, Or.inr (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨1, by decide, Or.inr (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨2, by decide, Or.inr (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
    · exact ⟨3, by decide, Or.inr (by rcases h with ⟨rfl, rfl, rfl, rfl⟩; decide)⟩
  · intro h
    obtain ⟨k, hk, hs⟩ := h
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases hs with hs | hs <;>
      simp [paperShift] at hs <;>
      rcases hs with ⟨rfl, rfl, rfl, rfl⟩ <;> simp [DihedralImage]

theorem adjN_iff_paperAdjacentN {n : Nat} (u w : Fin n → Bool) :
    adjN u w ↔ paperAdjacentN u w := by
  constructor
  · intro h
    obtain ⟨i, hne, hrest⟩ := h
    exact ⟨i, fun k hk => hrest k hk, hne⟩
  · intro h
    obtain ⟨i, hrest, hne⟩ := h
    exact ⟨i, hne, hrest⟩

theorem faceVertex_eq_label {n : Nat} (i j : Fin n) (v : Fin n → Bool) :
    ∀ x : Fin 4, faceVertex i j v x = paperFaceLabel i j v x := by
  intro x
  rcases fin4_cases x with rfl | rfl | rfl | rfl
  · rfl
  · exact flip_eq_paperFlip i v
  · exact flip_eq_paperFlip j v
  · show flip i (flip j v) = paperFlip i (paperFlip j v)
    rw [flip_eq_paperFlip j v, flip_eq_paperFlip i (paperFlip j v)]

theorem onFace_iff_paper {n : Nat} (i j : Fin n) (v w : Fin n → Bool) :
    OnFace i j v w ↔ paperFaceMember i j v w := by
  unfold OnFace paperFaceMember
  rw [flip_eq_paperFlip i v, flip_eq_paperFlip j v, ← flip_eq_paperFlip j v,
      flip_eq_paperFlip i (flip j v)]

/-! ## Clause bridges -/

theorem paperShift_images : ∀ a b c d : Fin 4,
    paperDihedral a b c d ↔ DihedralImage a b c d :=
  fun a b c d => (dihedral_iff_paper a b c d).symm

theorem encode_eq_paperEncode : ∀ x : Bool × Bool, encode x = paperEncode x := by
  intro x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> rfl

theorem sigma_eq_paperSigma : ∀ x : Fin 4, sigma x = paperSigma x := by
  decide

theorem sigmaPow_eq_paper : ∀ (k : Nat) (x : Fin 4), sigmaPow k x = paperSigmaPow k x := by
  intro k
  induction k with
  | zero => intro x; rfl
  | succ k ih =>
    intro x
    show sigma (sigmaPow k x) = paperSigma (paperSigmaPow k x)
    rw [ih, sigma_eq_paperSigma]

theorem cayley_walk_eq : paperCayleyWalk.map paperEncode = [0, 1, 3, 2, 0] := by
  decide

theorem parity_eq_paper : ∀ x : Fin 4, parity x = paperParity x := by
  decide

theorem curl_eq_paper : ∀ ω : Fin 4 → Fin 4 → Int, curl ω = paperCirculation ω := by
  intro ω
  unfold curl paperCirculation
  simp [List.map, List.foldl]

theorem faceCurl_eq_paper {n : Nat} (i j : Fin n) (v : Fin n → Bool)
    (f : (Fin n → Bool) → Int) :
    faceCurl i j v (dgradN f) = paperFaceCirculation i j v f := by
  unfold faceCurl dgradN paperFaceCirculation
  rw [flip_eq_paperFlip i v, flip_eq_paperFlip j v, ← flip_eq_paperFlip j v,
      flip_eq_paperFlip i (flip j v)]

theorem all_true_iff : ∀ a b c d : Bool,
    [a, b, c, d].all (· = true) = true ↔ (a = true ∧ b = true ∧ c = true ∧ d = true) := by
  decide

theorem tanner_four_iff_paper {m n : Nat} (H : Fin m → Fin n → Bool) :
    HasTannerFourCycle H ↔ paperTannerFourCycle H := by
  constructor
  · intro h
    obtain ⟨i1, i2, j1, j2, hi, hj, h1, h2, h3, h4⟩ := h
    exact ⟨i1, i2, j1, j2, hi, hj, (all_true_iff _ _ _ _).mpr ⟨h1, h2, h3, h4⟩⟩
  · intro h
    obtain ⟨i1, i2, j1, j2, hi, hj, hall⟩ := h
    obtain ⟨h1, h2, h3, h4⟩ := (all_true_iff _ _ _ _).mp hall
    exact ⟨i1, i2, j1, j2, hi, hj, h1, h2, h3, h4⟩

theorem rowsShare_iff_paper {m n : Nat} (H : Fin m → Fin n → Bool) :
    (¬ RowsShareTwo H) ↔ paperNoTwoRowsShareTwo H := by
  constructor
  · intro h i1 i2 hi j1 j2 hj ⟨a, b, c, d⟩
    exact h ⟨i1, i2, hi, j1, j2, hj, a, b, c, d⟩
  · intro h ⟨i1, i2, hi, j1, j2, hj, a, b, c, d⟩
    exact h i1 i2 hi j1 j2 hj ⟨a, b, c, d⟩

/-! ### Overlap cardinality -/

theorem nodup_finRange : ∀ n, (List.finRange n).Nodup := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ, List.nodup_cons]
    constructor
    · intro h
      obtain ⟨k, _, hk⟩ := List.mem_map.mp h
      exact Fin.succ_ne_zero k hk
    · exact List.Pairwise.map Fin.succ (fun a b h hs => h (Fin.succ_inj.mp hs)) ih

theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ l : List α, l.Nodup → (l.filter p).Nodup := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro h
    rw [List.nodup_cons] at h
    by_cases hp : p a = true
    · rw [List.filter_cons_of_pos hp, List.nodup_cons]
      constructor
      · intro hm
        exact h.1 (List.mem_filter.mp hm).1
      · exact ih h.2
    · rw [List.filter_cons_of_neg hp]
      exact ih h.2

/-- A nodup list containing two distinct elements has length at least two. -/
theorem two_le_length_of_nodup_mem {α : Type} :
    ∀ l : List α, l.Nodup → ∀ a b : α, a ∈ l → b ∈ l → a ≠ b → 2 ≤ l.length := by
  intro l
  induction l with
  | nil => intro _ a b ha; cases ha
  | cons x xs ih =>
    intro hnd a b ha hb hab
    rw [List.nodup_cons] at hnd
    cases xs with
    | nil =>
      simp at ha hb
      exact absurd (ha.trans hb.symm) hab
    | cons y ys => simp

theorem two_le_filter_length {n : Nat} (p : Fin n → Bool) {j1 j2 : Fin n}
    (hne : j1 ≠ j2) (h1 : p j1 = true) (h2 : p j2 = true) :
    2 ≤ ((List.finRange n).filter (fun j => p j)).length := by
  apply two_le_length_of_nodup_mem _ (nodup_filter _ _ (nodup_finRange n)) j1 j2
  · simp [List.mem_filter, List.mem_finRange, h1]
  · simp [List.mem_filter, List.mem_finRange, h2]
  · exact hne

theorem filter_length_two_witness {n : Nat} (p : Fin n → Bool)
    (h : 2 ≤ ((List.finRange n).filter (fun j => p j)).length) :
    ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ p j1 = true ∧ p j2 = true := by
  let l := (List.finRange n).filter (fun j => p j)
  have hnd : l.Nodup := nodup_filter _ _ (nodup_finRange n)
  match hl : l with
  | [] =>
    have hl0 : l.length = 0 := by rw [hl]; rfl
    have hh : 2 ≤ l.length := h
    omega
  | [a] =>
    have hl1 : l.length = 1 := by rw [hl]; rfl
    have hh : 2 ≤ l.length := h
    omega
  | a :: b :: rest =>
    have hab : a ≠ b := by
      have hnd' : (a :: b :: rest).Nodup := hl ▸ hnd
      rw [List.nodup_cons] at hnd'
      intro e
      exact hnd'.1 (by simp [e])
    have ha : p a = true := by
      have hm : a ∈ l := by rw [hl]; simp
      have hm' : a ∈ (List.finRange n).filter (fun j => p j) := hm
      have := List.mem_filter.mp hm'
      simpa using this.2
    have hb : p b = true := by
      have hm : b ∈ l := by rw [hl]; simp
      have hm' : b ∈ (List.finRange n).filter (fun j => p j) := hm
      have := List.mem_filter.mp hm'
      simpa using this.2
    exact ⟨a, b, hab, ha, hb⟩

theorem paperOverlap_ge_two_iff {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) :
    2 ≤ paperOverlap H i1 i2 ↔
      ∃ j1 j2 : Fin n, j1 ≠ j2 ∧ shared H i1 i2 j1 ∧ shared H i1 i2 j2 := by
  constructor
  · intro h
    obtain ⟨j1, j2, hne, h1, h2⟩ :=
      filter_length_two_witness (fun j => H i1 j && H i2 j) h
    exact ⟨j1, j2, hne, (Bool.and_eq_true _ _).mp h1, (Bool.and_eq_true _ _).mp h2⟩
  · intro h
    obtain ⟨j1, j2, hne, s1, s2⟩ := h
    apply two_le_filter_length (fun j => H i1 j && H i2 j) hne
    · simp [s1.1, s1.2]
    · simp [s2.1, s2.2]

theorem overlap_le_one_iff_paper {m n : Nat} (H : Fin m → Fin n → Bool) (i1 i2 : Fin m) :
    rowOverlap H i1 i2 ≤ 1 ↔ paperOverlap H i1 i2 ≤ 1 := by
  constructor
  · intro h
    by_cases hp : paperOverlap H i1 i2 ≤ 1
    · exact hp
    · have h2 : 2 ≤ paperOverlap H i1 i2 := by omega
      obtain ⟨j1, j2, hne, s1, s2⟩ := (paperOverlap_ge_two_iff H i1 i2).mp h2
      have := two_shared_overlap H i1 i2 hne s1 s2
      omega
  · intro h
    by_cases hr : rowOverlap H i1 i2 ≤ 1
    · exact hr
    · have h2 : 2 ≤ rowOverlap H i1 i2 := by omega
      obtain ⟨j1, j2, hne, s1, s2⟩ := (rowOverlap_ge_two_iff H i1 i2).mp h2
      have := (paperOverlap_ge_two_iff H i1 i2).mpr ⟨j1, j2, hne, s1, s2⟩
      omega

/-! ### Cycles -/

def toPaperNode {m n : Nat} : TannerNode m n → PaperNode m n
  | .check i => .chk i
  | .var j => .vr j

def ofPaperNode {m n : Nat} : PaperNode m n → TannerNode m n
  | .chk i => .check i
  | .vr j => .var j

theorem of_to_node {m n : Nat} : ∀ x : TannerNode m n, ofPaperNode (toPaperNode x) = x := by
  intro x; cases x <;> rfl

theorem to_of_node {m n : Nat} : ∀ x : PaperNode m n, toPaperNode (ofPaperNode x) = x := by
  intro x; cases x <;> rfl

theorem toPaperNode_inj {m n : Nat} : ∀ x y : TannerNode m n, toPaperNode x = toPaperNode y → x = y := by
  intro x y h
  have := congrArg ofPaperNode h
  rwa [of_to_node, of_to_node] at this

theorem tannerAdj_iff_paper {m n : Nat} (H : Fin m → Fin n → Bool) :
    ∀ x y : TannerNode m n, tannerAdj H x y ↔ paperTannerAdj H (toPaperNode x) (toPaperNode y) := by
  intro x y
  cases x <;> cases y <;> rfl

theorem side_eq_paper {m n : Nat} : ∀ x : TannerNode m n, isCheck x = paperSide (toPaperNode x) := by
  intro x; cases x <;> rfl

theorem nodup_map_toPaper {m n : Nat} :
    ∀ xs : List (TannerNode m n), xs.Nodup → (xs.map toPaperNode).Nodup := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons a xs ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      exact h.1 (toPaperNode_inj b a he ▸ hb)
    · exact ih h.2

theorem nodup_map_ofPaper {m n : Nat} :
    ∀ xs : List (PaperNode m n), xs.Nodup → (xs.map ofPaperNode).Nodup := by
  intro xs
  induction xs with
  | nil => intro _; simp
  | cons a xs ih =>
    intro h
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b, hb, he⟩ := List.mem_map.mp hm
      have : b = a := by
        have := congrArg toPaperNode he
        rwa [to_of_node, to_of_node] at this
      exact h.1 (this ▸ hb)
    · exact ih h.2

theorem getElem?_map_to {m n : Nat} (xs : List (TannerNode m n)) (k : Nat) :
    (xs.map toPaperNode)[k]? = xs[k]?.map toPaperNode := by
  simp [List.getElem?_map]

theorem cycle_to_paper {m n : Nat} {H : Fin m → Fin n → Bool} {xs : List (TannerNode m n)}
    (hc : IsTannerCycle H xs) : paperCycle H (xs.map toPaperNode) := by
  obtain ⟨hpos, h3, hnd, hadj⟩ := hc
  refine ⟨by simpa using h3, nodup_map_toPaper xs hnd, ?_⟩
  intro k hk
  have hk' : k < xs.length := by simpa using hk
  have hlen : (xs.map toPaperNode).length = xs.length := List.length_map _
  have a := hadj k hk'
  have g1 : cycGet xs hpos k = xs.get ⟨k, hk'⟩ := cycGet_of_lt xs hpos k hk'
  have hk1 : (k + 1) % xs.length < xs.length := Nat.mod_lt _ hpos
  have g2 : cycGet xs hpos (k + 1) = xs.get ⟨(k + 1) % xs.length, hk1⟩ := by
    unfold cycGet
    rfl
  rw [g1, g2] at a
  have e1 : (xs.map toPaperNode)[k]? = some (toPaperNode (xs.get ⟨k, hk'⟩)) := by
    rw [getElem?_map_to, List.getElem?_eq_getElem hk']
    rfl
  have hmod : (k + 1) % (xs.map toPaperNode).length = (k + 1) % xs.length := by rw [hlen]
  have e2 : (xs.map toPaperNode)[(k + 1) % (xs.map toPaperNode).length]? =
      some (toPaperNode (xs.get ⟨(k + 1) % xs.length, hk1⟩)) := by
    rw [hmod, getElem?_map_to, List.getElem?_eq_getElem hk1]
    rfl
  simp only [e1, e2]
  exact (tannerAdj_iff_paper H _ _).mp a

theorem cycle_of_paper {m n : Nat} {H : Fin m → Fin n → Bool} {ys : List (PaperNode m n)}
    (hc : paperCycle H ys) : IsTannerCycle H (ys.map ofPaperNode) := by
  obtain ⟨h3, hnd, hadj⟩ := hc
  have hlen : (ys.map ofPaperNode).length = ys.length := List.length_map _
  have hpos : 0 < (ys.map ofPaperNode).length := by omega
  refine ⟨hpos, by omega, nodup_map_ofPaper ys hnd, ?_⟩
  intro k hk
  have hk' : k < ys.length := by omega
  have a := hadj k hk'
  have g1 : cycGet (ys.map ofPaperNode) hpos k = (ys.map ofPaperNode).get ⟨k, hk⟩ :=
    cycGet_of_lt _ hpos k hk
  have hk1 : (k + 1) % ys.length < ys.length := Nat.mod_lt _ (by omega)
  have g2 : cycGet (ys.map ofPaperNode) hpos (k + 1) =
      (ys.map ofPaperNode).get ⟨(k + 1) % ys.length, by rw [hlen]; exact hk1⟩ := by
    unfold cycGet
    congr 1
    apply Fin.ext
    simp [hlen]
  rw [g1, g2]
  -- relate getElem? 
  cases hy1 : ys[k]? with
  | none =>
    have : ¬ k < ys.length := by
      intro hlt
      have := List.getElem?_eq_getElem hlt
      simp [this] at hy1
    exact absurd hk' this
  | some y1 =>
    cases hy2 : ys[(k + 1) % ys.length]? with
    | none =>
      have : ¬ (k + 1) % ys.length < ys.length := by
        intro hlt
        have := List.getElem?_eq_getElem hlt
        simp [this] at hy2
      exact absurd hk1 this
    | some y2 =>
      simp [hy1, hy2] at a
      have ey1 : ys.get ⟨k, hk'⟩ = y1 := by
        have := List.getElem?_eq_getElem hk'
        rw [hy1] at this
        exact Option.some.inj this.symm
      have ey2 : ys.get ⟨(k + 1) % ys.length, hk1⟩ = y2 := by
        have := List.getElem?_eq_getElem hk1
        rw [hy2] at this
        exact Option.some.inj this.symm
      have m1 : (ys.map ofPaperNode).get ⟨k, hk⟩ = ofPaperNode y1 := by
        rw [List.get_eq_getElem, List.getElem_map]
        exact congrArg ofPaperNode ey1
      have m2 : (ys.map ofPaperNode).get ⟨(k + 1) % ys.length, by rw [hlen]; exact hk1⟩ =
          ofPaperNode y2 := by
        rw [List.get_eq_getElem, List.getElem_map]
        exact congrArg ofPaperNode ey2
      rw [m1, m2]
      have := (tannerAdj_iff_paper H (ofPaperNode y1) (ofPaperNode y2)).mpr
      rw [to_of_node, to_of_node] at this
      exact this a

theorem even_transfer {m n : Nat} (H : Fin m → Fin n → Bool)
    (h : ∀ xs : List (TannerNode m n), IsTannerCycle H xs → xs.length % 2 = 0) :
    ∀ ys : List (PaperNode m n), paperCycle H ys → ys.length % 2 = 0 := by
  intro ys hy
  have := h _ (cycle_of_paper hy)
  simpa using this

theorem even_transfer_back {m n : Nat} (H : Fin m → Fin n → Bool)
    (h : ∀ ys : List (PaperNode m n), paperCycle H ys → ys.length % 2 = 0) :
    ∀ xs : List (TannerNode m n), IsTannerCycle H xs → xs.length % 2 = 0 := by
  intro xs hx
  have := h _ (cycle_to_paper hx)
  simpa using this

theorem girth_transfer {m n : Nat} (H : Fin m → Fin n → Bool)
    (h : ∀ xs : List (TannerNode m n), IsTannerCycle H xs → 6 ≤ xs.length) :
    ∀ ys : List (PaperNode m n), paperCycle H ys → 6 ≤ ys.length := by
  intro ys hy
  have := h _ (cycle_of_paper hy)
  simpa using this

theorem girth_transfer_back {m n : Nat} (H : Fin m → Fin n → Bool)
    (h : ∀ ys : List (PaperNode m n), paperCycle H ys → 6 ≤ ys.length) :
    ∀ xs : List (TannerNode m n), IsTannerCycle H xs → 6 ≤ xs.length := by
  intro xs hx
  have := h _ (cycle_to_paper hx)
  simpa using this

/-! ## Correspondence -/

theorem hypercube_to_paper (h : formal_hypercube) :
    paperDifferInTwoBits 0 3 ∧ ¬ paperAdjacent 0 3 ∧
    paperFourCycle 0 1 3 2 ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d → paperDihedral a b c d) ∧
    (∀ (n : Nat) (i j : Fin n), i ≠ j → ∀ v : Fin n → Bool,
      (∀ x y : Fin 4, paperFaceLabel i j v x = paperFaceLabel i j v y → x = y) ∧
      (∀ x, paperFaceMember i j v (paperFaceLabel i j v x)) ∧
      (∀ w, paperFaceMember i j v w → ∃ x, paperFaceLabel i j v x = w) ∧
      (∀ x y : Fin 4, paperAdjacent x y ↔
        paperAdjacentN (paperFaceLabel i j v x) (paperFaceLabel i j v y)) ∧
      paperFaceLabel i j v 0 = v ∧
      paperFaceLabel i j v 1 = paperFlip i v ∧
      paperFaceLabel i j v 3 = paperFlip i (paperFlip j v) ∧
      paperFaceLabel i j v 2 = paperFlip j v ∧
      paperAdjacentN (paperFaceLabel i j v 0) (paperFaceLabel i j v 1) ∧
      paperAdjacentN (paperFaceLabel i j v 1) (paperFaceLabel i j v 3) ∧
      paperAdjacentN (paperFaceLabel i j v 3) (paperFaceLabel i j v 2) ∧
      paperAdjacentN (paperFaceLabel i j v 2) (paperFaceLabel i j v 0)) := by
  obtain ⟨hdist, hna, hcyc, huniq, hface⟩ := h
  refine ⟨(hamming_two_iff_paper 0 3).mp hdist,
    fun hp => hna ((adj2_iff_paperAdjacent 0 3).mpr hp),
    (fourCycle_iff_paper 0 1 3 2).mp hcyc, ?_, ?_⟩
  · intro a b c d hp
    exact (dihedral_iff_paper a b c d).mp (huniq a b c d ((fourCycle_iff_paper a b c d).mpr hp))
  · intro n i j hij v
    obtain ⟨hinj, hon, hhit, hadj, h0, h1, h3, h2⟩ := hface n i j hij v
    have lab := faceVertex_eq_label i j v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y he
      exact hinj x y (by rw [lab x, lab y, he])
    · intro x
      rw [← lab x]
      exact (onFace_iff_paper i j v _).mp (hon x)
    · intro w hw
      obtain ⟨x, hx⟩ := hhit w ((onFace_iff_paper i j v w).mpr hw)
      exact ⟨x, by rw [← lab x, hx]⟩
    · intro x y
      rw [← lab x, ← lab y]
      exact (adj2_iff_paperAdjacent x y).symm.trans
        ((hadj x y).trans (adjN_iff_paperAdjacentN _ _))
    · rw [← lab 0]; exact h0
    · rw [← lab 1, h1, flip_eq_paperFlip]
    · rw [← lab 3, h3, flip_eq_paperFlip j v, flip_eq_paperFlip i (paperFlip j v)]
    · rw [← lab 2, h2, flip_eq_paperFlip]
    · rw [← lab 0, ← lab 1]
      exact (adjN_iff_paperAdjacentN _ _).mp ((hadj 0 1).mp (by decide))
    · rw [← lab 1, ← lab 3]
      exact (adjN_iff_paperAdjacentN _ _).mp ((hadj 1 3).mp (by decide))
    · rw [← lab 3, ← lab 2]
      exact (adjN_iff_paperAdjacentN _ _).mp ((hadj 3 2).mp (by decide))
    · rw [← lab 2, ← lab 0]
      exact (adjN_iff_paperAdjacentN _ _).mp ((hadj 2 0).mp (by decide))

theorem paper_to_hypercube
    (h : paperDifferInTwoBits 0 3 ∧ ¬ paperAdjacent 0 3 ∧
    paperFourCycle 0 1 3 2 ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d → paperDihedral a b c d) ∧
    (∀ (n : Nat) (i j : Fin n), i ≠ j → ∀ v : Fin n → Bool,
      (∀ x y : Fin 4, paperFaceLabel i j v x = paperFaceLabel i j v y → x = y) ∧
      (∀ x, paperFaceMember i j v (paperFaceLabel i j v x)) ∧
      (∀ w, paperFaceMember i j v w → ∃ x, paperFaceLabel i j v x = w) ∧
      (∀ x y : Fin 4, paperAdjacent x y ↔
        paperAdjacentN (paperFaceLabel i j v x) (paperFaceLabel i j v y)) ∧
      paperFaceLabel i j v 0 = v ∧
      paperFaceLabel i j v 1 = paperFlip i v ∧
      paperFaceLabel i j v 3 = paperFlip i (paperFlip j v) ∧
      paperFaceLabel i j v 2 = paperFlip j v ∧
      paperAdjacentN (paperFaceLabel i j v 0) (paperFaceLabel i j v 1) ∧
      paperAdjacentN (paperFaceLabel i j v 1) (paperFaceLabel i j v 3) ∧
      paperAdjacentN (paperFaceLabel i j v 3) (paperFaceLabel i j v 2) ∧
      paperAdjacentN (paperFaceLabel i j v 2) (paperFaceLabel i j v 0))) :
    formal_hypercube := by
  obtain ⟨hdist, hna, hcyc, huniq, hface⟩ := h
  refine ⟨(hamming_two_iff_paper 0 3).mpr hdist,
    fun ha => hna ((adj2_iff_paperAdjacent 0 3).mp ha),
    (fourCycle_iff_paper 0 1 3 2).mpr hcyc, ?_, ?_⟩
  · intro a b c d hc
    exact (dihedral_iff_paper a b c d).mpr (huniq a b c d ((fourCycle_iff_paper a b c d).mp hc))
  · intro n i j hij v
    obtain ⟨hinj, hon, hhit, hadj, h0, h1, h3, h2, _⟩ := hface n i j hij v
    have lab := faceVertex_eq_label i j v
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y he
      exact hinj x y (by rw [← lab x, ← lab y, he])
    · intro x
      rw [lab x]
      exact (onFace_iff_paper i j v _).mpr (hon x)
    · intro w hw
      obtain ⟨x, hx⟩ := hhit w ((onFace_iff_paper i j v w).mp hw)
      exact ⟨x, by rw [lab x, hx]⟩
    · intro x y
      rw [lab x, lab y]
      exact (adj2_iff_paperAdjacent x y).trans
        ((hadj x y).trans (adjN_iff_paperAdjacentN _ _).symm)
    · rw [lab 0]; exact h0
    · rw [lab 1, h1, ← flip_eq_paperFlip]
    · rw [lab 3, h3, ← flip_eq_paperFlip j v, ← flip_eq_paperFlip i (flip j v)]
    · rw [lab 2, h2, ← flip_eq_paperFlip]

theorem klein_to_paper (h : formal_klein) :
    (paperCayleyWalk.map paperEncode) = [0, 1, 3, 2, 0] ∧
    (∀ y : Fin 4, ∃ x : Fin 4, paperSigma x = y) ∧
    (∀ x y : Fin 4, paperSigma x = paperSigma y → x = y) ∧
    (∀ x, paperSigmaPow 4 x = x) ∧
    (∀ k : Nat, k = 1 ∨ k = 2 ∨ k = 3 → ¬ ∀ x, paperSigmaPow k x = x) ∧
    (paperCayleyWalk.map paperEncode).getD 1 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 0 0) ∧
    (paperCayleyWalk.map paperEncode).getD 2 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 1 0) ∧
    (paperCayleyWalk.map paperEncode).getD 3 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 2 0) ∧
    (paperCayleyWalk.map paperEncode).getD 4 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 3 0) := by
  obtain ⟨_, hbij, hord, hmatch⟩ := h
  refine ⟨cayley_walk_eq, ?_, ?_, ?_, ?_, by decide, by decide, by decide, by decide⟩
  · intro y
    obtain ⟨x, hx⟩ := hbij.2.2.2 y
    exact ⟨x, by rw [← sigma_eq_paperSigma, hx]⟩
  · intro x y he
    exact hbij.2.2.1 x y (by rw [sigma_eq_paperSigma, sigma_eq_paperSigma, he])
  · intro x
    rw [← sigmaPow_eq_paper]
    exact hord.1 x
  · intro k hk hall
    have hk' : 1 ≤ k ∧ k ≤ 3 := by omega
    apply hord.2 k hk'.1 hk'.2
    intro x
    rw [sigmaPow_eq_paper]
    exact hall x

theorem paper_to_klein
    (h : (paperCayleyWalk.map paperEncode) = [0, 1, 3, 2, 0] ∧
    (∀ y : Fin 4, ∃ x : Fin 4, paperSigma x = y) ∧
    (∀ x y : Fin 4, paperSigma x = paperSigma y → x = y) ∧
    (∀ x, paperSigmaPow 4 x = x) ∧
    (∀ k : Nat, k = 1 ∨ k = 2 ∨ k = 3 → ¬ ∀ x, paperSigmaPow k x = x) ∧
    (paperCayleyWalk.map paperEncode).getD 1 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 0 0) ∧
    (paperCayleyWalk.map paperEncode).getD 2 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 1 0) ∧
    (paperCayleyWalk.map paperEncode).getD 3 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 2 0) ∧
    (paperCayleyWalk.map paperEncode).getD 4 0 = paperSigma ((paperCayleyWalk.map paperEncode).getD 3 0)) :
    formal_klein := by
  obtain ⟨_, hsurj, hinj, h4, hne, _⟩ := h
  refine ⟨cayley_trace, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, sigma_matches_cayley⟩
  · exact sigma_bijective.1
  · exact sigma_bijective.2.1
  · intro x y he
    exact hinj x y (by rw [← sigma_eq_paperSigma, ← sigma_eq_paperSigma]; exact he)
  · intro y
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨x, by rw [sigma_eq_paperSigma]; exact hx⟩
  · intro x
    rw [sigmaPow_eq_paper]
    exact h4 x
  · intro k h1 h3 hall
    apply hne k (by omega)
    intro x
    rw [← sigmaPow_eq_paper]
    exact hall x

theorem parity_to_paper (h : formal_parity) :
    (∀ x : Fin 4, paperParity x = false ↔ (x = 0 ∨ x = 3)) ∧
    (∀ x : Fin 4, paperParity x = true ↔ (x = 1 ∨ x = 2)) ∧
    (∀ x y : Fin 4, paperAdjacent x y → paperParity x ≠ paperParity y) ∧
    (∀ x y : Fin 4, paperParity x = false → paperParity y = true → paperAdjacent x y) ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d →
      paperParity a = paperParity c ∧ paperParity b = paperParity d ∧ paperParity a ≠ paperParity b) := by
  obtain ⟨hflip, heven, halt⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; rw [← parity_eq_paper]; exact even_parity_iff x
  · intro x; rw [← parity_eq_paper]; exact odd_parity_iff x
  · intro x y ha
    rw [← parity_eq_paper, ← parity_eq_paper]
    exact hflip x y ((adj2_iff_paperAdjacent x y).mpr ha)
  · intro x y hx hy
    apply (adj2_iff_paperAdjacent x y).mp
    apply heven x y
    · rwa [parity_eq_paper]
    · rwa [parity_eq_paper]
  · intro a b c d hc
    have := halt a b c d ((fourCycle_iff_paper a b c d).mpr hc)
    simpa [parity_eq_paper] using this

theorem paper_to_parity
    (h : (∀ x : Fin 4, paperParity x = false ↔ (x = 0 ∨ x = 3)) ∧
    (∀ x : Fin 4, paperParity x = true ↔ (x = 1 ∨ x = 2)) ∧
    (∀ x y : Fin 4, paperAdjacent x y → paperParity x ≠ paperParity y) ∧
    (∀ x y : Fin 4, paperParity x = false → paperParity y = true → paperAdjacent x y) ∧
    (∀ a b c d : Fin 4, paperFourCycle a b c d →
      paperParity a = paperParity c ∧ paperParity b = paperParity d ∧ paperParity a ≠ paperParity b)) :
    formal_parity := by
  obtain ⟨_, _, hflip, heven, halt⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro x y ha
    have := hflip x y ((adj2_iff_paperAdjacent x y).mp ha)
    rwa [parity_eq_paper, parity_eq_paper]
  · intro x y hx hy
    apply (adj2_iff_paperAdjacent x y).mpr
    apply heven x y
    · rwa [← parity_eq_paper]
    · rwa [← parity_eq_paper]
  · intro a b c d hc
    have := halt a b c d ((fourCycle_iff_paper a b c d).mp hc)
    simpa [← parity_eq_paper] using this

theorem curl_to_paper (h : formal_curl) :
    (∀ f : Fin 4 → Int, paperCirculation (fun u v => f v - f u) = 0) ∧
    (∀ (n : Nat) (i j : Fin n) (v : Fin n → Bool) (f : (Fin n → Bool) → Int),
      paperFaceCirculation i j v f = 0) ∧
    (∀ ω : Fin 4 → Fin 4 → Int, (∀ u v, ω u v = - ω v u) →
      ((∃ f : Fin 4 → Int, ∀ u v : Fin 4, paperAdjacent u v → ω u v = f v - f u) ↔
        paperCirculation ω = 0)) := by
  obtain ⟨hz, hf, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro f
    rw [← curl_eq_paper]
    exact hz f
  · intro n i j v f
    rw [← faceCurl_eq_paper]
    exact hf n i j v f
  · intro ω ha
    have hgrad : (∃ f : Fin 4 → Int, ∀ u v : Fin 4, paperAdjacent u v → ω u v = f v - f u) ↔
        IsEdgeGradient ω := by
      constructor
      · intro ⟨f, hf'⟩
        exact ⟨f, fun u v huv => hf' u v ((adj2_iff_paperAdjacent u v).mp huv)⟩
      · intro ⟨f, hf'⟩
        exact ⟨f, fun u v huv => hf' u v ((adj2_iff_paperAdjacent u v).mpr huv)⟩
    rw [hgrad, ← curl_eq_paper]
    exact hc ω ha

theorem paper_to_curl
    (h : (∀ f : Fin 4 → Int, paperCirculation (fun u v => f v - f u) = 0) ∧
    (∀ (n : Nat) (i j : Fin n) (v : Fin n → Bool) (f : (Fin n → Bool) → Int),
      paperFaceCirculation i j v f = 0) ∧
    (∀ ω : Fin 4 → Fin 4 → Int, (∀ u v, ω u v = - ω v u) →
      ((∃ f : Fin 4 → Int, ∀ u v : Fin 4, paperAdjacent u v → ω u v = f v - f u) ↔
        paperCirculation ω = 0))) :
    formal_curl := by
  obtain ⟨hz, hf, hc⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro f
    have := hz f
    rwa [← curl_eq_paper] at this
  · intro n i j v f
    have := hf n i j v f
    rwa [← faceCurl_eq_paper] at this
  · intro ω ha
    have hgrad : IsEdgeGradient ω ↔
        (∃ f : Fin 4 → Int, ∀ u v : Fin 4, paperAdjacent u v → ω u v = f v - f u) := by
      constructor
      · intro ⟨f, hf'⟩
        exact ⟨f, fun u v huv => hf' u v ((adj2_iff_paperAdjacent u v).mpr huv)⟩
      · intro ⟨f, hf'⟩
        exact ⟨f, fun u v huv => hf' u v ((adj2_iff_paperAdjacent u v).mp huv)⟩
    rw [hgrad, curl_eq_paper]
    exact hc ω ha

theorem c4_iff_paper {m n : Nat} (H : Fin m → Fin n → Bool) :
    C4Free H ↔ ¬ paperTannerFourCycle H := by
  constructor
  · intro h hp
    exact h ((tanner_four_iff_paper H).mpr hp)
  · intro h hp
    exact h ((tanner_four_iff_paper H).mp hp)

theorem tanner_to_paper (h : formal_tanner) :
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ paperNoTwoRowsShareTwo H) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ ∀ i1 i2 : Fin m, i1 ≠ i2 → paperOverlap H i1 i2 ≤ 1) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ a b, paperTannerAdj H a b → paperSide a ≠ paperSide b) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ xs, paperCycle H xs → xs.length % 2 = 0) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) → ∀ xs, paperCycle H xs → 6 ≤ xs.length) := by
  obtain ⟨hrows, hcard, hbip, heven, hgirth⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n H
    rw [← c4_iff_paper]
    exact (hrows m n H).trans (rowsShare_iff_paper H)
  · intro m n H
    rw [← c4_iff_paper]
    constructor
    · intro hc i1 i2 hi
      exact (overlap_le_one_iff_paper H i1 i2).mp ((hcard m n H).mp hc i1 i2 hi)
    · intro hp
      apply (hcard m n H).mpr
      intro i1 i2 hi
      exact (overlap_le_one_iff_paper H i1 i2).mpr (hp i1 i2 hi)
  · intro m n H a b hab
    have := hbip m n H (ofPaperNode a) (ofPaperNode b) (by
      have := (tannerAdj_iff_paper H (ofPaperNode a) (ofPaperNode b)).mpr
      rw [to_of_node, to_of_node] at this
      exact this hab)
    rwa [side_eq_paper, side_eq_paper, to_of_node, to_of_node] at this
  · intro m n H
    exact even_transfer H (heven m n H)
  · intro m n H hfree
    apply girth_transfer H
    apply hgirth m n H
    exact (c4_iff_paper H).mpr hfree

theorem paper_to_tanner
    (h : (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ paperNoTwoRowsShareTwo H) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) ↔ ∀ i1 i2 : Fin m, i1 ≠ i2 → paperOverlap H i1 i2 ≤ 1) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ a b, paperTannerAdj H a b → paperSide a ≠ paperSide b) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      ∀ xs, paperCycle H xs → xs.length % 2 = 0) ∧
    (∀ (m n : Nat) (H : Fin m → Fin n → Bool),
      (¬ paperTannerFourCycle H) → ∀ xs, paperCycle H xs → 6 ≤ xs.length)) :
    formal_tanner := by
  obtain ⟨hrows, hcard, hbip, heven, hgirth⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m n H
    rw [c4_iff_paper]
    exact (hrows m n H).trans (rowsShare_iff_paper H).symm
  · intro m n H
    rw [c4_iff_paper]
    constructor
    · intro hc i1 i2 hi
      exact (overlap_le_one_iff_paper H i1 i2).mpr ((hcard m n H).mp hc i1 i2 hi)
    · intro hp
      apply (hcard m n H).mpr
      intro i1 i2 hi
      exact (overlap_le_one_iff_paper H i1 i2).mp (hp i1 i2 hi)
  · intro m n H a b hab
    have := hbip m n H (toPaperNode a) (toPaperNode b) ((tannerAdj_iff_paper H a b).mp hab)
    rwa [← side_eq_paper, ← side_eq_paper] at this
  · intro m n H
    exact even_transfer_back H (heven m n H)
  · intro m n H hfree xs hc
    have := hgirth m n H ((c4_iff_paper H).mp hfree)
    exact girth_transfer_back H this xs hc

/-- The formal development is equivalent to the independent transcription of the Main Theorem.
The proof translates each of the five clauses; it is not reflexivity. -/
theorem intended_correspondence : formal_claim ↔ paper_claim := by
  constructor
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨hypercube_to_paper h1, klein_to_paper h2, parity_to_paper h3,
      curl_to_paper h4, tanner_to_paper h5⟩
  · intro h
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    exact ⟨paper_to_hypercube h1, paper_to_klein h2, paper_to_parity h3,
      paper_to_curl h4, paper_to_tanner h5⟩

/-- Public locked form of the Main Theorem, obtained from the correspondence. -/
theorem main_theorem_locked : paper_claim :=
  intended_correspondence.mp formal_claim_proved

end Gray4Cycle.Semantics


