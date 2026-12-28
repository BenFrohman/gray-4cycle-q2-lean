/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Gray4Cycle.Hypercube

/-!
# Discrete curl and boundary exactness on the 2-faces of Q₂ and Qₙ

For a scalar potential `f`, the discrete gradient is `df(u, v) = f v - f u`.
The signed circulation around the Gray cycle `0 → 1 → 3 → 2 → 0` is
`curl ω = ω 0 1 + ω 1 3 + ω 3 2 + ω 2 0`.
-/

namespace Gray4Cycle

/-- Discrete gradient of an integer potential on Q₂. -/
def dgrad (f : Fin 4 → Int) (u v : Fin 4) : Int := f v - f u

/-- Signed circulation around `0 → 1 → 3 → 2 → 0`. -/
def curl (ω : Fin 4 → Fin 4 → Int) : Int := ω 0 1 + ω 1 3 + ω 3 2 + ω 2 0

/-- Antisymmetry of a 1-cochain. -/
def Antisym (ω : Fin 4 → Fin 4 → Int) : Prop := ∀ u v, ω u v = - ω v u

/-- `ω` is a discrete gradient on the edges of Q₂. -/
def IsEdgeGradient (ω : Fin 4 → Fin 4 → Int) : Prop :=
  ∃ f : Fin 4 → Int, ∀ u v : Fin 4, adj2 u v → ω u v = dgrad f u v

theorem dgrad_antisym (f : Fin 4 → Int) : Antisym (dgrad f) := by
  intro u v
  simp [dgrad]
  omega

/-- **Exactness on the square.** `curl (df) = 0` for every integer potential `f`. -/
theorem curl_dgrad (f : Fin 4 → Int) : curl (dgrad f) = 0 := by
  show f 1 - f 0 + (f 3 - f 1) + (f 2 - f 3) + (f 0 - f 2) = 0
  omega

/-- A discrete gradient on the edges has vanishing circulation. -/
theorem curl_zero_of_edge_gradient (ω : Fin 4 → Fin 4 → Int) (h : IsEdgeGradient ω) :
    curl ω = 0 := by
  obtain ⟨f, hf⟩ := h
  have h01 : ω 0 1 = f 1 - f 0 := hf 0 1 (by decide)
  have h13 : ω 1 3 = f 3 - f 1 := hf 1 3 (by decide)
  have h32 : ω 3 2 = f 2 - f 3 := hf 3 2 (by decide)
  have h20 : ω 2 0 = f 0 - f 2 := hf 2 0 (by decide)
  show ω 0 1 + ω 1 3 + ω 3 2 + ω 2 0 = 0
  omega

/-- Potential reconstructed from an antisymmetric cochain with vanishing circulation. -/
def potentialOf (ω : Fin 4 → Fin 4 → Int) : Fin 4 → Int := fun x =>
  match x.val with
  | 0 => 0
  | 1 => ω 0 1
  | 2 => ω 0 2
  | _ => ω 0 1 + ω 1 3

theorem potentialOf_zero (ω : Fin 4 → Fin 4 → Int) : potentialOf ω 0 = 0 := rfl
theorem potentialOf_one (ω : Fin 4 → Fin 4 → Int) : potentialOf ω 1 = ω 0 1 := rfl
theorem potentialOf_two (ω : Fin 4 → Fin 4 → Int) : potentialOf ω 2 = ω 0 2 := rfl
theorem potentialOf_three (ω : Fin 4 → Fin 4 → Int) : potentialOf ω 3 = ω 0 1 + ω 1 3 := rfl

/-- If `ω` is antisymmetric and `curl ω = 0`, then `ω` agrees on every edge of Q₂
with the gradient of `potentialOf ω`. -/
theorem edge_gradient_of_curl_zero (ω : Fin 4 → Fin 4 → Int)
    (ha : Antisym ω) (hc : curl ω = 0) : IsEdgeGradient ω := by
  refine ⟨potentialOf ω, ?_⟩
  have h20 : ω 2 0 = - ω 0 2 := ha 2 0
  have h32 : ω 3 2 = - ω 2 3 := ha 3 2
  have h10 : ω 1 0 = - ω 0 1 := ha 1 0
  have h31 : ω 3 1 = - ω 1 3 := ha 3 1
  have hc' : ω 0 1 + ω 1 3 + ω 3 2 + ω 2 0 = 0 := hc
  intro u v huv
  rcases fin4_cases u with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases v with rfl | rfl | rfl | rfl
  · exact absurd huv (by decide)
  · show ω 0 1 = potentialOf ω 1 - potentialOf ω 0
    rw [potentialOf_one, potentialOf_zero]; omega
  · show ω 0 2 = potentialOf ω 2 - potentialOf ω 0
    rw [potentialOf_two, potentialOf_zero]; omega
  · exact absurd huv (by decide)
  · show ω 1 0 = potentialOf ω 0 - potentialOf ω 1
    rw [potentialOf_one, potentialOf_zero]; omega
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · show ω 1 3 = potentialOf ω 3 - potentialOf ω 1
    rw [potentialOf_three, potentialOf_one]; omega
  · show ω 2 0 = potentialOf ω 0 - potentialOf ω 2
    rw [potentialOf_two, potentialOf_zero]; omega
  · exact absurd huv (by decide)
  · exact absurd huv (by decide)
  · show ω 2 3 = potentialOf ω 3 - potentialOf ω 2
    rw [potentialOf_three, potentialOf_two]; omega
  · exact absurd huv (by decide)
  · show ω 3 1 = potentialOf ω 1 - potentialOf ω 3
    rw [potentialOf_one, potentialOf_three]; omega
  · show ω 3 2 = potentialOf ω 2 - potentialOf ω 3
    rw [potentialOf_two, potentialOf_three]; omega
  · exact absurd huv (by decide)

/-- **Converse on Q₂.** An antisymmetric 1-cochain is a discrete gradient on the edges
of Q₂ if and only if its signed circulation around `0 → 1 → 3 → 2 → 0` vanishes. -/
theorem edge_gradient_iff_curl_zero (ω : Fin 4 → Fin 4 → Int) (ha : Antisym ω) :
    IsEdgeGradient ω ↔ curl ω = 0 :=
  ⟨curl_zero_of_edge_gradient ω, edge_gradient_of_curl_zero ω ha⟩

/-! ## 2-faces of Qₙ -/

/-- Discrete gradient of an integer potential on Qₙ. -/
def dgradN {n : Nat} (f : (Fin n → Bool) → Int) (u v : Fin n → Bool) : Int := f v - f u

/-- Signed circulation of a cochain around the boundary
`v → flip i v → flip i (flip j v) → flip j v → v` of a 2-face. -/
def faceCurl {n : Nat} (i j : Fin n) (v : Fin n → Bool)
    (ω : (Fin n → Bool) → (Fin n → Bool) → Int) : Int :=
  ω v (flip i v) +
  ω (flip i v) (flip i (flip j v)) +
  ω (flip i (flip j v)) (flip j v) +
  ω (flip j v) v

/-- **Exactness on every 2-face of Qₙ.** The signed circulation of `df` around the
boundary of every 2-face vanishes. -/
theorem faceCurl_dgradN {n : Nat} (i j : Fin n) (v : Fin n → Bool)
    (f : (Fin n → Bool) → Int) : faceCurl i j v (dgradN f) = 0 := by
  unfold faceCurl dgradN
  omega

/-- The face circulation pulled back along the labelling is the circulation on Q₂. -/
theorem faceCurl_pullback {n : Nat} (i j : Fin n) (v : Fin n → Bool)
    (ω : (Fin n → Bool) → (Fin n → Bool) → Int) :
    faceCurl i j v ω =
      curl (fun x y => ω (faceVertex i j v x) (faceVertex i j v y)) := rfl

end Gray4Cycle
