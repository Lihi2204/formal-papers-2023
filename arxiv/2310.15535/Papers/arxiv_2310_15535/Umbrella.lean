module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio J. Pan-Collantes, "Integrable
   (3+1)-dimensional generalization for dispersionless Davey--Stewartson system",
   arXiv:2310.15535 (v1), https://arxiv.org/abs/2310.15535, DOI:
   https://doi.org/10.1007/s12346-024-01009-9. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_15535.DaveyStewartsonReduction
public import Papers.arxiv_2310_15535.Defs
public import Papers.arxiv_2310_15535.LaxCompatibility

/-!
# Integrable (3+1)-Dimensional Generalization for Dispersionless Davey--Stewartson System

Complete Lean 4 formalization of **Antonio J. Pan-Collantes**, *"Integrable (3+1)-dimensional
generalization for dispersionless Davey--Stewartson system"*, `arXiv:2310.15535v1`
(`Qualitative Theory of Dynamical Systems`, Volume 23, article 151, 2024;
DOI: `10.1007/s12346-024-01009-9`), formalized under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) without external pillar axioms or open-conjecture
hypotheses.

## Formalized Results

1. **Contact Lax Pairs and Dispersionless Preliminaries
   (`Papers.arxiv_2310_15535.LaxCompatibility`, `PaperLib.Analysis.PDE.ContactLaxPair`)**:
   - **Proposition 1**: Compatibility of the
     nonisospectral contact Lax pair $L = \partial_y - X_f$, $M = \partial_t - X_g$ is equivalent
     to the zero-curvature equation $f_t - g_y + \{f, g\} = 0$
     (`Papers.arxiv_2310_15535.proposition_one_zero_curvature`).
   - **Chain-rule expansion & Remark 1**: Chain-rule decomposition in field components
     (`Papers.arxiv_2310_15535.eq_five_ext_zero_curvature`) and symplectic Hamiltonian Lax
     reduction under $z$-independence (`Papers.arxiv_2310_15535.remark_one_hamiltonian_reduction`,
     `Papers.arxiv_2310_15535.remark_one_hamiltonian_lax_reduction`).
   - **Dispersionless matrix form & evolutionary determinant** (`\label{nuevo4D}`, eq. (12)):
     Equivalence of eq. (11) with the $6 \times 6$ dispersionless PDE matrix form
     (`Papers.arxiv_2310_15535.isNuevo4DSolutionOn_iff_dispersionless`), closed-form determinant
     $cv(3cu^4 v - 4qu^3 - 16rv^3 + 4su^2 v)$ (`Papers.arxiv_2310_15535.nuevo4DEvolMatrix_det`),
     and invertibility of the $z$-evolutionary matrix
     (`Papers.arxiv_2310_15535.isUnit_nuevo4DEvolMatrix`).
   - **Theorem 1 (Lax-pair compatibility)**: Exact identification of eq. (13) with contact
     operators for
     $f = u + v/p$, $g = rp^2 + wp + s + q/p + cv^2/p^2$, Laurent expansion of
     $f_t - g_y + \{f, g\}$, and full equivalence between solving eq. (11) and commutativity
     $[L, M]\chi = 0$ (`Papers.arxiv_2310_15535.theorem_one_lax_pair`,
     `Papers.arxiv_2310_15535.theorem_one_contact_lax_pair`).
   - **Remarks 2 and 3 & strictly `(3+1)`D witness**: Specialization at
     $c = 0$, $q = s = 0$ to Sergyeyev's system (`remark_two_sergyeyev_example1`), proof that
     eq. (15) does not lie in Sergyeyev's polynomial (eq. 6) or simple-pole rational (eq. 7)
     admissible classes (`remark_three_not_admissible_poly`, `remark_three_not_admissible_rat_f`,
     `remark_three_not_admissible_rat`), and a smooth strictly $(3+1)$-dimensional witness with
     $r_z \neq 0$ and nondegenerate evolutionary determinant
     (`exists_strictly_3d1_nuevo4D_solution`).

2. **Davey--Stewartson Reduction, Lifting, and Witnesses
   (`Papers.arxiv_2310_15535.DaveyStewartsonReduction`)**:
   - Equivalence of the three-field and two-field $(2+1)$D dDS systems eqs. (9)–(10)
     (`isDDSOn_of_isDDSSystemOn`, `isDDSSystemOn_of_isDDSOn`).
   - **Theorem 1 (`c = -1` reduction & generalization)**: Equivalence of $z$-independent $r = 1$
     solutions of eq. (11) with eq. (17) (`isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn`),
     substitution equivalence with the intermediate $(U, S, W)$ system eq. (18) at $c = -1$
     (`isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn`), rearrangements eqs. (19)–(21) yielding dDS
     (`suw_eq_rearranged_eq19`, `suw_diff_x_eq20`, `isDDSOn_of_isSUWSolutionOn`), converse
     Poincaré rectangle lifting of arbitrary smooth dDS solutions on open convex boxes to `nuevo4D`
     with compatible contact and Hamiltonian Lax pairs (`exists_isSUWSolutionOn_of_isDDSOn`,
     `isDDSOn_lifts_to_nuevo4D`), and a global non-constant smooth witness
     (`exists_nonconstant_dDS_witness`).

## Main declarations

* `Papers.arxiv_2310_15535.proposition_one_zero_curvature`
* `Papers.arxiv_2310_15535.eq_five_ext_zero_curvature`
* `Papers.arxiv_2310_15535.nuevo4DEvolMatrix_det`
* `Papers.arxiv_2310_15535.isUnit_nuevo4DEvolMatrix`
* `Papers.arxiv_2310_15535.theorem_one_lax_pair`
* `Papers.arxiv_2310_15535.theorem_one_contact_lax_pair`
* `Papers.arxiv_2310_15535.theorem_one`
* `Papers.arxiv_2310_15535.remark_two_sergyeyev_example1`
* `Papers.arxiv_2310_15535.remark_three_not_admissible_poly`
* `Papers.arxiv_2310_15535.remark_three_not_admissible_rat`
* `Papers.arxiv_2310_15535.isDDSOn_of_isSUWSolutionOn`
* `Papers.arxiv_2310_15535.isDDSOn_lifts_to_nuevo4D`
* `Papers.arxiv_2310_15535.exists_strictly_3d1_nuevo4D_solution`
* `Papers.arxiv_2310_15535.exists_nonconstant_dDS_witness`

## Source correspondence

* `arXiv:2310.15535v1` Section 2, Section 3, Section 4 -> `Papers.arxiv_2310_15535.Defs`,
  `Papers.arxiv_2310_15535.LaxCompatibility`,
  `Papers.arxiv_2310_15535.DaveyStewartsonReduction`, and `theorem_one` below.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2310_15535

open PaperLib

local notation "cS" => TauCeti.CoordinateSpace

/-- **Theorem 1** (`arXiv:2310.15535v1`, Section 3): (1) on any open domain $\Omega_4$ with $C^2$
fields and $v \neq 0$, system (11) is equivalent to compatibility of the explicit contact Lax pair
(13); (2) at $c = -1$, any $z$-independent solution with $r = 1$ arising via the substitution
`subU, subV, subW, subQ, subS` from $(U, S, W)$ solves `dDS`, and conversely any smooth `dDS`
solution $(U, S)$ with $U \neq 0$ on an open convex box lifts to a solution of system (11) at
$c = -1$ admitting compatible contact and Hamiltonian Lax pairs. -/
theorem theorem_one :
    (∀ {c : ℝ} {u v w r q s : cS 4 → ℝ} {Ω₄ : Set (cS 4)},
      IsOpen Ω₄ → ContDiffOn ℝ 2 u Ω₄ → ContDiffOn ℝ 2 v Ω₄ → ContDiffOn ℝ 2 w Ω₄ →
      ContDiffOn ℝ 2 r Ω₄ → ContDiffOn ℝ 2 q Ω₄ → ContDiffOn ℝ 2 s Ω₄ →
      (∀ x ∈ Ω₄, v x ≠ 0) →
      (IsNuevo4DSolutionOn c u v w r q s Ω₄ ↔ IsCompatibleNuevo4DLaxPairOn c u v w r q s Ω₄)) ∧
    (∀ {δ : ℝ}, δ ≠ 0 → ∀ {U S W : cS 3 → ℝ} {Ω₃ : Set (cS 3)},
      IsOpen Ω₃ → ContDiffOn ℝ 2 U Ω₃ → ContDiffOn ℝ 3 S Ω₃ → ContDiffOn ℝ 2 W Ω₃ →
      (∀ η ∈ Ω₃, U η ≠ 0) →
      IsNuevo4DSolutionOn (-1) (fun ξ ↦ subU S (dropZ3 ξ)) (fun ξ ↦ subV δ U (dropZ3 ξ))
        (fun ξ ↦ subW S (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ subQ δ U S (dropZ3 ξ))
        (fun ξ ↦ subS δ S W (dropZ3 ξ)) (zLift4 Ω₃) →
      IsDDSOn δ U S Ω₃) ∧
    (∀ {Ix Iy It : Set ℝ}, IsOpen Ix → IsOpen Iy → IsOpen It → Convex ℝ Ix → Convex ℝ Iy →
      ∀ {x₀ y₀ : ℝ}, x₀ ∈ Ix → y₀ ∈ Iy → ∀ {δ : ℝ}, δ ≠ 0 → ∀ {U S : cS 3 → ℝ},
      IsDDSOn δ U S (box3 Ix Iy It) → ContDiffOn ℝ 3 U (box3 Ix Iy It) →
      ContDiffOn ℝ 4 S (box3 Ix Iy It) → (∀ η ∈ box3 Ix Iy It, U η ≠ 0) →
      ∃ u v w q s : cS 3 → ℝ,
        IsNuevo4DSolutionOn (-1) (fun ξ ↦ u (dropZ3 ξ)) (fun ξ ↦ v (dropZ3 ξ))
          (fun ξ ↦ w (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ q (dropZ3 ξ))
          (fun ξ ↦ s (dropZ3 ξ)) (zLift4 (box3 Ix Iy It)) ∧
        IsCompatibleNuevo4DLaxPairOn (-1) (fun ξ ↦ u (dropZ3 ξ)) (fun ξ ↦ v (dropZ3 ξ))
          (fun ξ ↦ w (dropZ3 ξ)) (fun _ ↦ 1) (fun ξ ↦ q (dropZ3 ξ))
          (fun ξ ↦ s (dropZ3 ξ)) (zLift4 (box3 Ix Iy It)) ∧
        ContactLaxPair.IsCompatibleHamiltonianLaxPairOn (nuevo3DF u v)
          (nuevo3DG (-1) v w q s) (spectralLift3 (box3 Ix Iy It))) := by
  refine ⟨fun hΩ hu hv hw hr hq hs hv0 ↦ theorem_one_lax_pair hΩ hu hv hw hr hq hs hv0, ?_, ?_⟩
  · intro δ hδ U S W Ω₃ hΩ hU hS hW hU0 h4
    have h3 := (isNuevo4DSolutionOn_zIndep_one_iff_isNuevo3DSolutionOn hΩ).mp h4
    have hsuw := (isNuevo3DSolutionOn_sub_iff_isSUWSolutionOn hδ hΩ hU hS hW hU0).mp h3
    exact isDDSOn_of_isSUWSolutionOn hδ hΩ hsuw
  · intro Ix Iy It hIx hIy hIt hcIx hcIy x₀ y₀ hx₀ hy₀ δ hδ U S hdds hU3 hS4 hU0
    obtain ⟨u, v, w, q, s, _, h4, _, hham⟩ :=
      isDDSOn_lifts_to_nuevo4D hIx hIy hIt hcIx hcIy hx₀ hy₀ hδ hdds hU3 hS4 hU0
    have hΩ4 := isOpen_zLift4 (isOpen_box3 hIx hIy hIt)
    have h4' := h4; rw [isNuevo4DSolutionOn_iff] at h4'
    rcases h4' with ⟨hu, hv, hw, hr, hq, hs, hv0, _⟩
    have hlax := (theorem_one_lax_pair hΩ4 hu hv hw hr hq hs hv0).mp h4
    exact ⟨u, v, w, q, s, h4, hlax, hham⟩

end Papers.arxiv_2310_15535
