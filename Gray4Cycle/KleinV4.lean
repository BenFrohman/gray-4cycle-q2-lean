/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Gray4Cycle.Hypercube

/-!
# Klein four-group V₄ = ℤ₂ × ℤ₂ and its Cayley 4-cycle

`V₄` is `Bool × Bool` with componentwise exclusive-or. The generators are
`g1 = (false, true)` and `g2 = (true, false)`. The encoding sends
`(false,false) ↦ 0`, `(false,true) ↦ 1`, `(true,false) ↦ 2`, `(true,true) ↦ 3`.
-/

namespace Gray4Cycle

/-- The Klein four-group, as pairs of bits. -/
abbrev V4 := Bool × Bool

/-- Componentwise exclusive-or, the group operation of `V₄`. -/
def vmul (x y : V4) : V4 := (xor x.1 y.1, xor x.2 y.2)

/-- The identity element. -/
def vone : V4 := (false, false)

/-- First generator, encoded as `1`. -/
def g1 : V4 := (false, true)

/-- Second generator, encoded as `2`. -/
def g2 : V4 := (true, false)

/-- Encoding of `V₄` as vertices of Q₂. -/
def encode : V4 → Fin 4
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

/-- Decoding of vertices of Q₂ as elements of `V₄`. -/
def decode (k : Fin 4) : V4 :=
  match k.val with
  | 0 => (false, false)
  | 1 => (false, true)
  | 2 => (true, false)
  | _ => (true, true)

theorem encode_decode : ∀ k : Fin 4, encode (decode k) = k := by
  intro k
  rcases fin4_cases k with rfl | rfl | rfl | rfl <;> rfl

theorem decode_encode : ∀ x : V4, decode (encode x) = x := by
  intro x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> rfl

/-- `encode` is injective. -/
theorem encode_injective : ∀ x y : V4, encode x = encode y → x = y := by
  intro x y h
  have := congrArg decode h
  rwa [decode_encode, decode_encode] at this

/-- `encode` is surjective. -/
theorem encode_surjective : ∀ k : Fin 4, ∃ x : V4, encode x = k :=
  fun k => ⟨decode k, encode_decode k⟩

/-- The group operation is associative, commutative, unital, and every element is its own inverse. -/
theorem v4_group_laws :
    (∀ x y z : V4, vmul (vmul x y) z = vmul x (vmul y z)) ∧
    (∀ x y : V4, vmul x y = vmul y x) ∧
    (∀ x : V4, vmul x vone = x) ∧
    (∀ x : V4, vmul x x = vone) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (intro x; try intro y; try intro z) <;>
    (obtain ⟨a, b⟩ := x) <;> (try (obtain ⟨c, d⟩ := y)) <;> (try (obtain ⟨e, f⟩ := z)) <;>
    cases a <;> cases b <;> (try (cases c <;> cases d)) <;> (try (cases e <;> cases f)) <;> rfl

/-- Alternating the generators from the identity:
`p₀ = e`, `p₁ = p₀ g1`, `p₂ = p₁ g2`, `p₃ = p₂ g1`, `p₄ = p₃ g2`. -/
def cayley0 : V4 := vone
def cayley1 : V4 := vmul cayley0 g1
def cayley2 : V4 := vmul cayley1 g2
def cayley3 : V4 := vmul cayley2 g1
def cayley4 : V4 := vmul cayley3 g2

/-- **Cayley trace.** Alternating `g1` and `g2` from `(false, false)` traces
`0 → 1 → 3 → 2 → 0` under the encoding. -/
theorem cayley_trace :
    encode cayley0 = 0 ∧ encode cayley1 = 1 ∧ encode cayley2 = 3 ∧
    encode cayley3 = 2 ∧ encode cayley4 = 0 := by
  decide

/-- The encoded Cayley trace is the Gray 4-cycle of Q₂. -/
theorem cayley_trace_is_gray_cycle :
    IsFourCycle2 (encode cayley0) (encode cayley1) (encode cayley2) (encode cayley3) := by
  decide

/-- Each step of the Cayley trace multiplies by a generator, so consecutive encoded
vertices are adjacent in Q₂, and the two generators are used alternately. -/
theorem cayley_steps :
    cayley1 = vmul cayley0 g1 ∧ cayley2 = vmul cayley1 g2 ∧
    cayley3 = vmul cayley2 g1 ∧ cayley4 = vmul cayley3 g2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The 4-cycle permutation `σ`: `0 ↦ 1`, `1 ↦ 3`, `3 ↦ 2`, `2 ↦ 0`. -/
def sigma (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => 1
  | 1 => 3
  | 2 => 0
  | _ => 2

/-- The inverse permutation `σ³`: `1 ↦ 0`, `3 ↦ 1`, `2 ↦ 3`, `0 ↦ 2`. -/
def sigmaInv (x : Fin 4) : Fin 4 :=
  match x.val with
  | 0 => 2
  | 1 => 0
  | 2 => 3
  | _ => 1

/-- Iteration of `σ`. -/
def sigmaPow : Nat → Fin 4 → Fin 4
  | 0, x => x
  | k + 1, x => sigma (sigmaPow k x)

/-- `σ` is injective. -/
theorem sigma_injective : ∀ x y : Fin 4, sigma x = sigma y → x = y := by decide

/-- `σ` is surjective. -/
theorem sigma_surjective : ∀ y : Fin 4, ∃ x : Fin 4, sigma x = y := by decide

/-- `σ` is a bijection of `Fin 4`, hence an element of `S₄`: `sigmaInv` is a two-sided inverse. -/
theorem sigma_bijective :
    (∀ x, sigmaInv (sigma x) = x) ∧ (∀ x, sigma (sigmaInv x) = x) ∧
    (∀ x y : Fin 4, sigma x = sigma y → x = y) ∧ (∀ y : Fin 4, ∃ x : Fin 4, sigma x = y) := by
  decide

/-- `σ⁴` is the identity. -/
theorem sigma_pow_four : ∀ x : Fin 4, sigmaPow 4 x = x := by decide

/-- `σ`, `σ²` and `σ³` are not the identity. -/
theorem sigma_pow_ne_id :
    (¬ ∀ x : Fin 4, sigmaPow 1 x = x) ∧
    (¬ ∀ x : Fin 4, sigmaPow 2 x = x) ∧
    (¬ ∀ x : Fin 4, sigmaPow 3 x = x) := by
  decide

/-- **Exact order 4.** `σ⁴ = id` and `σᵏ ≠ id` for `k ∈ {1, 2, 3}`. -/
theorem sigma_order_four :
    (∀ x : Fin 4, sigmaPow 4 x = x) ∧
    (∀ k : Nat, 1 ≤ k → k ≤ 3 → ¬ ∀ x : Fin 4, sigmaPow k x = x) := by
  refine ⟨sigma_pow_four, ?_⟩
  intro k h1 h3
  have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl
  · exact sigma_pow_ne_id.1
  · exact sigma_pow_ne_id.2.1
  · exact sigma_pow_ne_id.2.2

/-- `σ` advances the encoded Cayley trace by one step, and the trace returns after four steps. -/
theorem sigma_matches_cayley :
    sigma (encode cayley0) = encode cayley1 ∧
    sigma (encode cayley1) = encode cayley2 ∧
    sigma (encode cayley2) = encode cayley3 ∧
    sigma (encode cayley3) = encode cayley0 := by
  decide

/-- `σ` is the permutation `(0 1 3 2)`: its values on all four points. -/
theorem sigma_values : sigma 0 = 1 ∧ sigma 1 = 3 ∧ sigma 3 = 2 ∧ sigma 2 = 0 := by
  decide

end Gray4Cycle
