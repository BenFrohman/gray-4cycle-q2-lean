/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Gray4Cycle.Hypercube

/-!
# Bipartite bit-parity forcing on Q₂

The bit parity of a vertex of Q₂ is the exclusive-or of its two bits. The even
vertices are `{0, 3}` and the odd vertices are `{1, 2}`. Q₂ is the complete
bipartite graph `K_{2,2}` between these two parts, so every 4-cycle alternates parity.
-/

namespace Gray4Cycle

/-- Bit parity: `false` means even popcount, `true` means odd popcount. -/
def parity (x : Fin 4) : Bool := xor (bit x 0) (bit x 1)

/-- Even-parity vertices are exactly `{0, 3}`. -/
theorem even_parity_iff : ∀ x : Fin 4, parity x = false ↔ (x = 0 ∨ x = 3) := by decide

/-- Odd-parity vertices are exactly `{1, 2}`. -/
theorem odd_parity_iff : ∀ x : Fin 4, parity x = true ↔ (x = 1 ∨ x = 2) := by decide

/-- Every edge of Q₂ joins an even-parity vertex to an odd-parity vertex. -/
theorem adj_flips_parity : ∀ x y : Fin 4, adj2 x y → parity x ≠ parity y := by decide

/-- Every even-parity vertex is adjacent to every odd-parity vertex, so Q₂ is `K_{2,2}`. -/
theorem even_adj_odd :
    ∀ x y : Fin 4, parity x = false → parity y = true → adj2 x y := by
  decide

/-- Conversely, adjacency is exactly the condition of opposite parity. -/
theorem adj_iff_opposite_parity : ∀ x y : Fin 4, adj2 x y ↔ parity x ≠ parity y := by
  decide

/-- **Parity alternation.** In every 4-cycle `(a, b, c, d)` of Q₂ the parities strictly
alternate: `parity a = parity c`, `parity b = parity d`, and `parity a ≠ parity b`. -/
theorem four_cycle_parity_alternates :
    ∀ a b c d : Fin 4, IsFourCycle2 a b c d →
      parity a = parity c ∧ parity b = parity d ∧ parity a ≠ parity b := by
  decide

/-- The two opposite pairs of the Gray cycle are the two parts of the bipartition. -/
theorem gray_cycle_parts :
    parity 0 = false ∧ parity 3 = false ∧ parity 1 = true ∧ parity 2 = true := by
  decide

end Gray4Cycle
