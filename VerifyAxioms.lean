/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Semantics

/-!
# Axiom audit

Prints the axioms of every public theorem and of `intended_correspondence`.
The only accepted axioms are `propext`, `Classical.choice` and `Quot.sound`.
-/

open Gray4Cycle Gray4Cycle.Semantics

#print axioms hamming_zero_three
#print axioms not_adj_zero_three
#print axioms gray_is_four_cycle
#print axioms four_cycle_unique_up_to_dihedral
#print axioms four_cycle_iff_dihedral
#print axioms two_face_iso_Q2
#print axioms face_carries_gray_cycle
#print axioms cayley_trace
#print axioms cayley_trace_is_gray_cycle
#print axioms sigma_bijective
#print axioms sigma_order_four
#print axioms sigma_matches_cayley
#print axioms adj_flips_parity
#print axioms even_adj_odd
#print axioms adj_iff_opposite_parity
#print axioms four_cycle_parity_alternates
#print axioms curl_dgrad
#print axioms faceCurl_dgradN
#print axioms edge_gradient_iff_curl_zero
#print axioms tanner_bipartite
#print axioms c4Free_iff_no_rows_share_two
#print axioms c4Free_iff_forall_rows
#print axioms c4Free_iff_rowOverlap_le_one
#print axioms tanner_cycle_even
#print axioms c4Free_cycle_length_ge_six
#print axioms c4Free_iff_girth_ge_six
#print axioms formal_claim_proved
#print axioms intended_correspondence
#print axioms main_theorem_locked
