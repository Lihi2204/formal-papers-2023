module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.DoubleDescription
public import Papers.arxiv_2312_10734.ChshDuality

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Rank–Nullity, Integer Rank Certificates, and $G$-Equivariance on $\mathrm{MP}$

This module establishes the rank–nullity duality and two-polytope Double Description vertex
survival theorem for $\overline{\mathrm{MP}} = \mathrm{MP} \cap \overline{\mathrm{CL}}$, a
verified exact integer Gaussian-elimination rank certificate engine on $\mathbb{R}^9$ proving that
all $120$ Mermin vertices are extreme points of $\mathrm{MP}$ and all $48$ $\bar T_1$ vertices
survive in $\mathrm{ext}(\overline{\mathrm{MP}})$, and $G$-invariance of `jointRank` and
`IsPolytopeNeighbor` on $\mathrm{MP}$, under standard Lean axioms.

## Main declarations

- `finrank_halfspaceLinSpan_add_finrank_ker`, `jointRank_add_finrank_ker`,
  `mem_extremePoints_inter_of_dd_conditions`, `prop4_1_printed_counterexample`:
  rank–nullity duality for `jointRank`, two-polytope Double Description survival under single-cut
  duality, neighbor non-positivity, and the non-neighbor cross-ratio inequality, and the
  $2\mathrm{D}$ counterexample to the literal statement of Proposition 4.1 without neighbor
  non-positivity.
- `nlAt`, `linOfIntRow`, `vecOfIntRow`, `dotInt9`, `checkIntRank9`,
  `finrank_halfspaceLinSpan_eq_of_checkIntRank9`, `activeMerminRowsForPair`,
  `jointRank_merminHalfspaces_eq_of_intVecs`:
  exact integer rank-certificate engine on `NonLocalVec`.
- `merminVertex_mem_extremePoints_merminPolytopeSet`,
  `merminT1VertexFinset_subset_extremePoints_barMPSet`:
  extremality of all $120$ Mermin vertices in $\mathrm{MP}$ and survival of all $48$ $\bar T_1$
  vertices in $\mathrm{ext}(\overline{\mathrm{MP}})$.
- `cliffordNonLocalLinearEquiv`, `jointRank_merminHalfspaces_cliffordActNonLocal`,
  `isPolytopeNeighbor_merminHalfspaces_cliffordActNonLocal_iff`:
  $G$-equivariance of active Mermin constraints, joint rank, and vertex adjacency on $\mathrm{MP}$.

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 3.1 (lines 648–715): extremality of the $120$ Mermin vertices in $\mathrm{MP}$.
  - Section 4, Proposition 4.1 (`\label{pro:DD for intersection of pair of polytopes}`,
    lines 735–765) and Appendix A.4 (lines 2492–2514): two-polytope DD survival.
  - Section 4.1, Proposition 4.3 (`\label{pro:type1-classical}`, second claim, lines 900–950):
    survival of $\bar T_1$ vertices in $\mathrm{ext}(\overline{\mathrm{MP}})$.
  - Section 4.2 (lines 1061–1090): symmetry reduction under $G$ for Mermin neighbor adjacency.

## Formalization Notes

- Proposition 4.1 (`\label{pro:DD for intersection of pair of polytopes}`,
  `ClassInt-v32.tex:735–762`, and Appendix A.4, `ClassInt-v32.tex:2492–2514`) omits neighbor
  non-positivity ($h_v \cdot w \le 0$ for adjacent $v, w \in V'_1$), restricts Condition (2) to
  $V_1 \setminus V'_1$ rather than $V_1$, and omits $h_v \cdot w > 0$ ($p \in (0, 1]$).
  `prop4_1_printed_counterexample` refutes the literal statement on
  $[-1, 1]^2 \subset \mathbb{R}^2$, while `mem_extremePoints_inter_of_dd_conditions` proves the
  repaired theorem (whose extra hypotheses hold automatically on
  $(\mathrm{MP}, \overline{\mathrm{CL}})$ by Proposition 4.8 and NN box non-negativity).
-/

public section

namespace Papers.arxiv_2312_10734

/-! ### 1. Rank–Nullity Duality for Joint Rank and Two-Polytope DD Survival -/

section RankDualityAndDDSurvival

private lemma dualAnnihilator_ker_eq_span {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] ℝ) :
    (LinearMap.ker f).dualAnnihilator = Submodule.span ℝ ({f} : Set (V →ₗ[ℝ] ℝ)) := by
  apply le_antisymm
  · intro φ hφ
    rw [Submodule.mem_dualAnnihilator] at hφ
    by_cases hf : f = 0
    · subst hf
      have h0 : φ = 0 := LinearMap.ext fun x => hφ x (by simp)
      simp [h0]
    · have hex : ∃ v0 : V, f v0 ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (LinearMap.ext hall)
      obtain ⟨v0, hv0⟩ := hex
      rw [Submodule.mem_span_singleton]
      refine ⟨φ v0 * (f v0)⁻¹, LinearMap.ext fun x => ?_⟩
      have hx_ker : x - (f x * (f v0)⁻¹) • v0 ∈ LinearMap.ker f := by
        simp [LinearMap.mem_ker, mul_assoc, inv_mul_cancel₀ hv0]
      have hφx := hφ _ hx_ker
      simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hφx
      simp only [LinearMap.smul_apply, smul_eq_mul]
      linear_combination -hφx
  · refine Submodule.span_le.mpr ?_
    rintro _ rfl
    rw [SetLike.mem_coe, Submodule.mem_dualAnnihilator]
    exact fun x hx => hx

/-- Rank–nullity identity for `halfspaceLinSpan`: the dimension of `halfspaceLinSpan S` plus the
dimension of $\bigcap_{h \in S} \ker h.\mathrm{lin}$ equals $\dim_{\mathbb{R}} V$. -/
lemma finrank_halfspaceLinSpan_add_finrank_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (S : Finset (Convex.AffineHalfspace ℝ V)) :
    Module.finrank ℝ (halfspaceLinSpan S) +
      Module.finrank ℝ (⨅ h ∈ S, LinearMap.ker h.lin : Submodule ℝ V) =
      Module.finrank ℝ V := by
  let K : Submodule ℝ V := ⨅ h ∈ S, LinearMap.ker h.lin
  have hK_eq : K = ⨅ h : S, LinearMap.ker h.1.lin :=
    (iInf_subtype (p := fun h => h ∈ S) (f := fun h : S => LinearMap.ker h.1.lin)).symm
  have hda : K.dualAnnihilator = halfspaceLinSpan S := by
    rw [hK_eq, Subspace.dualAnnihilator_iInf_eq]
    simp_rw [dualAnnihilator_ker_eq_span]
    rw [halfspaceLinSpan_def, iSup_subtype']
  have hquot := (Submodule.dualQuotEquivDualAnnihilator K).finrank_eq
  rw [Subspace.dual_finrank_eq, hda] at hquot
  rw [← hquot]
  exact Submodule.finrank_quotient_add_finrank K

/-- Rank–nullity identity for `jointRank`:
$\mathrm{rank}_H(x, y) + \dim_{\mathbb{R}} \bigcap_{h \in \mathcal{Z}_x \cap \mathcal{Z}_y}
\ker h.\mathrm{lin} = \dim_{\mathbb{R}} V$. -/
theorem jointRank_add_finrank_ker {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (H : Finset (Convex.AffineHalfspace ℝ V)) (x y : V) :
    jointRank H x y +
      Module.finrank ℝ (⨅ h ∈ jointActiveHalfspaces H x y, LinearMap.ker h.lin : Submodule ℝ V) =
      Module.finrank ℝ V := by
  rw [jointRank_def]
  exact finrank_halfspaceLinSpan_add_finrank_ker (jointActiveHalfspaces H x y)

/-- Two-polytope Double Description intersection survival under single-vertex violation duality,
neighbor non-positivity, and the non-neighbor cross-ratio inequality: any intermediate DD vertex
$u = p v + (1 - p) w$ obtained by cutting $v \in V'_1$ with its dual inequality $h_v \in H'_2$
survives as an extreme point of the full intersection $P_1 \cap P_2 =
\mathrm{Convex.polyhedron}\,(H_1 \cup H_2)$. -/
theorem mem_extremePoints_inter_of_dd_conditions {V : Type*} [AddCommGroup V] [Module ℝ V]
    [DecidableEq (Convex.AffineHalfspace ℝ V)]
    {H₁ H₂ H₂' : Finset (Convex.AffineHalfspace ℝ V)} {V₁ V₁' : Finset V}
    {φ : Convex.AffineHalfspace ℝ V → V}
    (hV₁' : V₁' ⊆ V₁) (hV₁ : (V₁ : Set V) ⊆ Convex.polyhedron H₁)
    (hcut : ∀ h ∈ H₂', ∀ x ∈ V₁, h.lin x - h.rhs < 0 ↔ x = φ h)
    (hbij : Set.BijOn φ H₂' V₁')
    (hrest : ∀ h ∈ H₂ \ H₂', ∀ x ∈ V₁, 0 ≤ h.lin x - h.rhs)
    (hnbr : ∀ v ∈ V₁', ∀ w ∈ V₁', IsPolytopeNeighbor H₁ v w →
      (Function.invFunOn φ H₂' v).lin w - (Function.invFunOn φ H₂' v).rhs ≤ 0)
    (hcross_nonnbr : ∀ v ∈ V₁', ∀ w ∈ V₁', w ≠ v → ¬ IsPolytopeNeighbor H₁ v w →
      let hv_h := Function.invFunOn φ H₂' v
      let hw_h := Function.invFunOn φ H₂' w
      (hv_h.lin v - hv_h.rhs) * (hw_h.lin w - hw_h.rhs) ≤
        (hv_h.lin w - hv_h.rhs) * (hw_h.lin v - hw_h.rhs))
    {v w : V} (hv : v ∈ V₁') (hw : w ∈ V₁) {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (heq : (Function.invFunOn φ H₂' v).lin (p • v + (1 - p) • w) =
      (Function.invFunOn φ H₂' v).rhs)
    (hgt : 0 < (Function.invFunOn φ H₂' v).lin w - (Function.invFunOn φ H₂' v).rhs) :
    p • v + (1 - p) • w ∈ Convex.polyhedron (H₁ ∪ H₂) ∧
      ∀ S ⊆ H₂, p • v + (1 - p) • w ∈ (Convex.polyhedron (H₁ ∪ S)).extremePoints ℝ →
        p • v + (1 - p) • w ∈ (Convex.polyhedron (H₁ ∪ H₂)).extremePoints ℝ := by
  refine Convex.two_polytope_dd_survival_of_bijOn hV₁' hV₁
    (fun h hh x hx => by rw [← sub_lt_zero]; exact hcut h hh x hx)
    hbij
    (fun h hh x hx => sub_nonneg.mp (hrest h hh x hx))
    (fun v' hv' w' hw' hne hlt => ?_)
    hv hw hp heq (sub_pos.mp hgt)
  have hnot_nbr : ¬ IsPolytopeNeighbor H₁ v' w' := fun hn =>
    not_le_of_gt (sub_pos.mpr hlt) (hnbr v' hv' w' hw' hn)
  exact hcross_nonnbr v' hv' w' hw' hne hnot_nbr

private noncomputable def prop41BoxH1 : Finset (Convex.AffineHalfspace ℝ (Fin 2 → ℝ)) := by
  classical
  exact {
    ⟨LinearMap.proj 0, -1⟩,
    ⟨-LinearMap.proj 0, -1⟩,
    ⟨LinearMap.proj 1, -1⟩,
    ⟨-LinearMap.proj 1, -1⟩
  }

private lemma mem_prop41BoxH1 {h : Convex.AffineHalfspace ℝ (Fin 2 → ℝ)} :
    h ∈ prop41BoxH1 ↔
      h = ⟨LinearMap.proj 0, -1⟩ ∨ h = ⟨-LinearMap.proj 0, -1⟩ ∨
        h = ⟨LinearMap.proj 1, -1⟩ ∨ h = ⟨-LinearMap.proj 1, -1⟩ := by
  classical simp [prop41BoxH1]

private lemma mem_polyhedron_prop41BoxH1 {x : Fin 2 → ℝ} :
    x ∈ Convex.polyhedron prop41BoxH1 ↔ -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [Convex.mem_polyhedron_iff]
  constructor
  · intro hx
    have h0 := hx ⟨LinearMap.proj 0, -1⟩ (mem_prop41BoxH1.mpr (Or.inl rfl))
    have h1 := hx ⟨-LinearMap.proj 0, -1⟩ (mem_prop41BoxH1.mpr (Or.inr (Or.inl rfl)))
    have h2 := hx ⟨LinearMap.proj 1, -1⟩ (mem_prop41BoxH1.mpr (Or.inr (Or.inr (Or.inl rfl))))
    have h3 := hx ⟨-LinearMap.proj 1, -1⟩ (mem_prop41BoxH1.mpr (Or.inr (Or.inr (Or.inr rfl))))
    simp only [LinearMap.proj_apply, LinearMap.neg_apply, neg_le_neg_iff] at h0 h1 h2 h3
    exact ⟨h0, h1, h2, h3⟩
  · rintro ⟨hx0, hx0', hx1, hx1'⟩ h hh
    rcases mem_prop41BoxH1.mp hh with rfl | rfl | rfl | rfl <;> simp [hx0, hx0', hx1, hx1']

private lemma boxCorner_mem_extremePoints {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (![a, b] : Fin 2 → ℝ) ∈ (Convex.polyhedron prop41BoxH1).extremePoints ℝ := by
  rw [Convex.mem_extremePoints_polyhedron_iff_iInf_ker_eq_bot]
  refine ⟨mem_polyhedron_prop41BoxH1.mpr (by rcases ha with rfl | rfl <;>
      rcases hb with rfl | rfl <;> norm_num), ?_⟩
  rw [Submodule.eq_bot_iff]
  intro y hy
  simp only [Submodule.mem_iInf, Convex.mem_activeHalfspaces_iff, LinearMap.mem_ker, and_imp] at hy
  have hy0 : y 0 = 0 := by
    rcases ha with rfl | rfl
    · simpa using hy ⟨-LinearMap.proj 0, -1⟩
        (mem_prop41BoxH1.mpr (Or.inr (Or.inl rfl))) (by simp)
    · simpa using hy ⟨LinearMap.proj 0, -1⟩ (mem_prop41BoxH1.mpr (Or.inl rfl)) (by simp)
  have hy1 : y 1 = 0 := by
    rcases hb with rfl | rfl
    · simpa using hy ⟨-LinearMap.proj 1, -1⟩
        (mem_prop41BoxH1.mpr (Or.inr (Or.inr (Or.inr rfl)))) (by simp)
    · simpa using hy ⟨LinearMap.proj 1, -1⟩
        (mem_prop41BoxH1.mpr (Or.inr (Or.inr (Or.inl rfl)))) (by simp)
  ext i; fin_cases i <;> simp [hy0, hy1]

private lemma extremePoints_prop41BoxH1 :
    (Convex.polyhedron prop41BoxH1).extremePoints ℝ =
      ({![1, 1], ![1, -1], ![-1, 1], ![-1, -1]} : Set (Fin 2 → ℝ)) := by
  ext x
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hx
    have hx' := hx
    rw [Convex.mem_extremePoints_polyhedron_iff_iInf_ker_eq_bot] at hx'
    obtain ⟨hmem, hbot⟩ := hx'
    obtain ⟨hx0l, hx0u, hx1l, hx1u⟩ := mem_polyhedron_prop41BoxH1.mp hmem
    have hx0 : x 0 = 1 ∨ x 0 = -1 := by
      by_contra hne
      push Not at hne
      have he0 : (Pi.single 0 1 : Fin 2 → ℝ) ∈
          (⨅ h ∈ Convex.activeHalfspaces prop41BoxH1 x, LinearMap.ker h.lin :
            Submodule ℝ (Fin 2 → ℝ)) := by
        simp only [Submodule.mem_iInf, Convex.mem_activeHalfspaces_iff, LinearMap.mem_ker, and_imp]
        intro h hh hact
        rcases mem_prop41BoxH1.mp hh with rfl | rfl | rfl | rfl
        · exfalso; apply hne.2; simpa using hact
        · exfalso; apply hne.1; simpa using hact
        · simp
        · simp
      rw [hbot] at he0
      simpa using congrFun ((Submodule.mem_bot ℝ).mp he0) 0
    have hx1 : x 1 = 1 ∨ x 1 = -1 := by
      by_contra hne
      push Not at hne
      have he1 : (Pi.single 1 1 : Fin 2 → ℝ) ∈
          (⨅ h ∈ Convex.activeHalfspaces prop41BoxH1 x, LinearMap.ker h.lin :
            Submodule ℝ (Fin 2 → ℝ)) := by
        simp only [Submodule.mem_iInf, Convex.mem_activeHalfspaces_iff, LinearMap.mem_ker, and_imp]
        intro h hh hact
        rcases mem_prop41BoxH1.mp hh with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exfalso; apply hne.2; simpa using hact
        · exfalso; apply hne.1; simpa using hact
      rw [hbot] at he1
      simpa using congrFun ((Submodule.mem_bot ℝ).mp he1) 1
    rcases hx0 with h0 | h0 <;> rcases hx1 with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1]
  · rintro (rfl | rfl | rfl | rfl)
    · exact boxCorner_mem_extremePoints (Or.inl rfl) (Or.inl rfl)
    · exact boxCorner_mem_extremePoints (Or.inl rfl) (Or.inr rfl)
    · exact boxCorner_mem_extremePoints (Or.inr rfl) (Or.inl rfl)
    · exact boxCorner_mem_extremePoints (Or.inr rfl) (Or.inr rfl)

private lemma isPolytopeNeighbor_prop41BoxH1 :
    IsPolytopeNeighbor prop41BoxH1 (![1, 1] : Fin 2 → ℝ) ![1, -1] := by
  rw [isPolytopeNeighbor_iff]
  refine ⟨boxCorner_mem_extremePoints (Or.inl rfl) (Or.inl rfl),
    boxCorner_mem_extremePoints (Or.inl rfl) (Or.inr rfl), ?_⟩
  have hker :
      (⨅ h ∈ jointActiveHalfspaces prop41BoxH1 (![1, 1] : Fin 2 → ℝ) ![1, -1],
        LinearMap.ker h.lin : Submodule ℝ (Fin 2 → ℝ)) =
      Submodule.span ℝ ({(Pi.single 1 1 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) := by
    apply le_antisymm
    · intro y hy
      simp only [Submodule.mem_iInf, mem_jointActiveHalfspaces_iff, LinearMap.mem_ker, and_imp]
        at hy
      have hy0 : y 0 = 0 := by
        simpa using hy ⟨-LinearMap.proj 0, -1⟩
          (mem_prop41BoxH1.mpr (Or.inr (Or.inl rfl))) (by simp) (by simp)
      rw [Submodule.mem_span_singleton]
      refine ⟨y 1, ?_⟩
      ext i; fin_cases i <;> simp [hy0]
    · refine Submodule.span_le.mpr ?_
      rintro y rfl
      simp only [SetLike.mem_coe, Submodule.mem_iInf, mem_jointActiveHalfspaces_iff,
        LinearMap.mem_ker, and_imp]
      intro h hh h1 h2
      rcases mem_prop41BoxH1.mp hh with rfl | rfl | rfl | rfl
      · norm_num at h1
      · simp
      · norm_num at h1
      · norm_num at h2
  have hfin1 :
      Module.finrank ℝ (⨅ h ∈ jointActiveHalfspaces prop41BoxH1 (![1, 1] : Fin 2 → ℝ) ![1, -1],
        LinearMap.ker h.lin : Submodule ℝ (Fin 2 → ℝ)) = 1 := by
    rw [hker]
    exact finrank_span_singleton (fun h => by simpa using congrFun h 1)
  have hr := jointRank_add_finrank_ker prop41BoxH1 (![1, 1] : Fin 2 → ℝ) ![1, -1]
  rw [hfin1, Module.finrank_pi, Fintype.card_fin] at hr
  simpa [Module.finrank_pi, Fintype.card_fin] using hr

/-- Counterexample in `Fin 2 → ℝ` refuting the literal statement of Proposition 4.1
(`\label{pro:DD for intersection of pair of polytopes}`, `ClassInt-v32.tex:735–762`) without the
neighbor non-positivity hypothesis: on $P_1 = [-1, 1]^2$, cutting adjacent vertices
$v = (1, 1), w = (1, -1) \in V'_1$ with $h_1(x, y) = 1 - x - 2y \ge 0$ and
$h_2(x, y) = 2 - 3x + 2y \ge 0$ satisfies all literal Conditions (1)–(3) and yields the
intermediate vertex $u = (1, 0) \in \mathrm{ext}(P_1 \cap \{h_1 \ge 0\})$, yet
$h_2(1, 0) = -1 < 0$ so $u \notin P_1 \cap P_2$. -/
theorem prop4_1_printed_counterexample [DecidableEq (Convex.AffineHalfspace ℝ (Fin 2 → ℝ))] :
    ∃ (H₁ H₂ H₂' : Finset (Convex.AffineHalfspace ℝ (Fin 2 → ℝ)))
      (V₁ V₁' : Finset (Fin 2 → ℝ)) (φ : Convex.AffineHalfspace ℝ (Fin 2 → ℝ) → (Fin 2 → ℝ))
      (v w u : Fin 2 → ℝ) (p : ℝ),
      (V₁ : Set (Fin 2 → ℝ)) = (Convex.polyhedron H₁).extremePoints ℝ ∧
      V₁' ⊆ V₁ ∧ H₂' ⊆ H₂ ∧
      (∀ h ∈ H₂', ∀ x ∈ V₁, h.lin x - h.rhs < 0 ↔ x = φ h) ∧
      Set.BijOn φ H₂' V₁' ∧
      (∀ h ∈ H₂ \ H₂', ∀ x ∈ V₁ \ V₁', 0 ≤ h.lin x - h.rhs) ∧
      (∀ v' ∈ V₁', ∀ w' ∈ V₁', ¬ IsPolytopeNeighbor H₁ v' w' →
        let hv_h := Function.invFunOn φ H₂' v'
        let hw_h := Function.invFunOn φ H₂' w'
        (hv_h.lin v' - hv_h.rhs) * (hw_h.lin w' - hw_h.rhs) ≤
          (hv_h.lin w' - hv_h.rhs) * (hw_h.lin v' - hw_h.rhs)) ∧
      v ∈ V₁' ∧ w ∈ V₁ ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ u = p • v + (1 - p) • w ∧
      (Function.invFunOn φ H₂' v).lin u = (Function.invFunOn φ H₂' v).rhs ∧
      u ∈ (Convex.polyhedron (insert (Function.invFunOn φ H₂' v) H₁)).extremePoints ℝ ∧
      u ∉ Convex.polyhedron (H₁ ∪ H₂) ∧
      u ∉ (Convex.polyhedron (H₁ ∪ H₂)).extremePoints ℝ := by
  let h₁ : Convex.AffineHalfspace ℝ (Fin 2 → ℝ) :=
    ⟨-(LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) - 2 • LinearMap.proj 1, -1⟩
  let h₂ : Convex.AffineHalfspace ℝ (Fin 2 → ℝ) :=
    ⟨-3 • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + 2 • LinearMap.proj 1, -2⟩
  let v11 : Fin 2 → ℝ := ![1, 1]
  let v1m : Fin 2 → ℝ := ![1, -1]
  let vm1 : Fin 2 → ℝ := ![-1, 1]
  let vmm : Fin 2 → ℝ := ![-1, -1]
  let V₁ : Finset (Fin 2 → ℝ) := {v11, v1m, vm1, vmm}
  let V₁' : Finset (Fin 2 → ℝ) := {v11, v1m}
  let H₂' : Finset (Convex.AffineHalfspace ℝ (Fin 2 → ℝ)) := {h₁, h₂}
  let H₂ : Finset (Convex.AffineHalfspace ℝ (Fin 2 → ℝ)) :=
    {h₁, h₂, ⟨LinearMap.proj 0, -1⟩, ⟨LinearMap.proj 1, -1⟩, ⟨-LinearMap.proj 1, -1⟩}
  let φ : Convex.AffineHalfspace ℝ (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun h => if h = h₁ then v11 else v1m
  have hh12 : h₁ ≠ h₂ := by
    intro heq
    have h0 := LinearMap.congr_fun (congrArg Convex.AffineHalfspace.lin heq) (![1, 0] : Fin 2 → ℝ)
    simp [h₁, h₂] at h0
  have hv11_ne : v11 ≠ v1m := fun h => by
    have := congrFun h 1; norm_num [v11, v1m] at this
  have hφ1 : φ h₁ = v11 := by simp [φ]
  have hφ2 : φ h₂ = v1m := by simp [φ, hh12.symm]
  have hbij : Set.BijOn φ H₂' V₁' := by
    refine ⟨?_, ?_, ?_⟩
    · intro h hh
      simp only [Finset.mem_coe, H₂', Finset.mem_insert, Finset.mem_singleton] at hh
      rcases hh with rfl | rfl <;> simp [V₁', hφ1, hφ2]
    · intro a ha b hb hab
      simp only [Finset.mem_coe, H₂', Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · rfl
      · exfalso; rw [hφ1, hφ2] at hab; exact hv11_ne hab
      · exfalso; rw [hφ2, hφ1] at hab; exact hv11_ne hab.symm
      · rfl
    · intro x hx
      simp only [Finset.mem_coe, V₁', Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨h₁, by simp [H₂'], hφ1⟩
      · exact ⟨h₂, by simp [H₂'], hφ2⟩
  have hinv1 : Function.invFunOn φ H₂' v11 = h₁ := by
    have hex : ∃ h ∈ (H₂' : Set _), φ h = v11 := ⟨h₁, by simp [H₂'], hφ1⟩
    exact hbij.injOn (Function.invFunOn_mem hex) (by simp [H₂'])
      ((Function.invFunOn_eq hex).trans hφ1.symm)
  have hinv2 : Function.invFunOn φ H₂' v1m = h₂ := by
    have hex : ∃ h ∈ (H₂' : Set _), φ h = v1m := ⟨h₂, by simp [H₂'], hφ2⟩
    exact hbij.injOn (Function.invFunOn_mem hex) (by simp [H₂'])
      ((Function.invFunOn_eq hex).trans hφ2.symm)
  let u : Fin 2 → ℝ := ![1, 0]
  have hu_comb : u = (1 / 2 : ℝ) • v11 + (1 - (1 / 2 : ℝ)) • v1m := by
    ext i; fin_cases i <;> simp [u, v11, v1m]; norm_num
  have hu_ext : u ∈ (Convex.polyhedron (insert h₁ prop41BoxH1)).extremePoints ℝ := by
    rw [Convex.mem_extremePoints_polyhedron_iff_iInf_ker_eq_bot]
    refine ⟨?_, ?_⟩
    · rw [Convex.mem_polyhedron_iff]
      intro h hh
      rcases Finset.mem_insert.mp hh with rfl | hh'
      · norm_num [h₁, u]
      · exact (mem_polyhedron_prop41BoxH1.mpr (by norm_num [u])) h hh'
    · rw [Submodule.eq_bot_iff]
      intro y hy
      simp only [Submodule.mem_iInf, Convex.mem_activeHalfspaces_iff, Finset.mem_insert,
        LinearMap.mem_ker, and_imp] at hy
      have hy0 : y 0 = 0 := by
        simpa using hy ⟨-LinearMap.proj 0, -1⟩
          (Or.inr (mem_prop41BoxH1.mpr (Or.inr (Or.inl rfl)))) (by simp [u])
      have hyh1 : -y 0 - 2 * y 1 = 0 := by
        simpa [h₁, u] using hy h₁ (Or.inl rfl) (by norm_num [h₁, u])
      ext i; fin_cases i
      · exact hy0
      · simp; linarith
  refine ⟨prop41BoxH1, H₂, H₂', V₁, V₁', φ, v11, v1m, u, 1 / 2, ?_, ?_, ?_, ?_, hbij, ?_, ?_,
    by simp [V₁'], by simp [V₁], by norm_num, hu_comb, ?_, ?_, ?_, ?_⟩
  · ext x
    rw [extremePoints_prop41BoxH1]
    simp [V₁, v11, v1m, vm1, vmm]
  · intro x hx
    simp only [V₁', Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [V₁]
  · intro h hh
    simp only [H₂', Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl <;> simp [H₂]
  · intro h hh x hx
    simp only [H₂', Finset.mem_insert, Finset.mem_singleton] at hh
    simp only [V₁, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hh with rfl | rfl
    · rw [hφ1]
      rcases hx with rfl | rfl | rfl | rfl
      · constructor
        · intro _; rfl
        · intro _; norm_num [h₁, v11]
      · constructor
        · intro hlt; norm_num [h₁, v1m] at hlt
        · intro heq; exfalso; exact hv11_ne heq.symm
      · constructor
        · intro hlt; norm_num [h₁, vm1] at hlt
        · intro heq; exfalso; have := congrFun heq 0; norm_num [vm1, v11] at this
      · constructor
        · intro hlt; norm_num [h₁, vmm] at hlt
        · intro heq; exfalso; have := congrFun heq 0; norm_num [vmm, v11] at this
    · rw [hφ2]
      rcases hx with rfl | rfl | rfl | rfl
      · constructor
        · intro hlt; norm_num [h₂, v11] at hlt
        · intro heq; exfalso; exact hv11_ne heq
      · constructor
        · intro _; rfl
        · intro _; norm_num [h₂, v1m]
      · constructor
        · intro hlt; norm_num [h₂, vm1] at hlt
        · intro heq; exfalso; have := congrFun heq 0; norm_num [vm1, v1m] at this
      · constructor
        · intro hlt; norm_num [h₂, vmm] at hlt
        · intro heq; exfalso; have := congrFun heq 0; norm_num [vmm, v1m] at this
  · intro h hh x hx
    simp only [Finset.mem_sdiff, H₂, H₂', V₁, V₁', Finset.mem_insert, Finset.mem_singleton,
      not_or] at hh hx
    rcases hh.1 with rfl | rfl | rfl | rfl | rfl
    · exact False.elim (hh.2.1 rfl)
    · exact False.elim (hh.2.2 rfl)
    · rcases hx.1 with rfl | rfl | rfl | rfl
      · exact False.elim (hx.2.1 rfl)
      · exact False.elim (hx.2.2 rfl)
      · norm_num [vm1]
      · norm_num [vmm]
    · rcases hx.1 with rfl | rfl | rfl | rfl
      · exact False.elim (hx.2.1 rfl)
      · exact False.elim (hx.2.2 rfl)
      · norm_num [vm1]
      · norm_num [vmm]
    · rcases hx.1 with rfl | rfl | rfl | rfl
      · exact False.elim (hx.2.1 rfl)
      · exact False.elim (hx.2.2 rfl)
      · norm_num [vm1]
      · norm_num [vmm]
  · intro v' hv' w' hw' hnot
    simp only [V₁', Finset.mem_insert, Finset.mem_singleton] at hv' hw'
    rcases hv' with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact le_rfl
    · exact False.elim (hnot isPolytopeNeighbor_prop41BoxH1)
    · exact False.elim (hnot isPolytopeNeighbor_prop41BoxH1.symm)
    · exact le_rfl
  · rw [hinv1]; norm_num [h₁, u]
  · rw [hinv1]; exact hu_ext
  · intro hu_mem
    have h2_mem : h₂ ∈ prop41BoxH1 ∪ H₂ := Finset.mem_union_right _ (by simp [H₂])
    have h2_ge := (Convex.mem_polyhedron_iff.mp hu_mem) h₂ h2_mem
    norm_num [h₂, u] at h2_ge
  · intro hu_ext_all
    have h2_mem : h₂ ∈ prop41BoxH1 ∪ H₂ := Finset.mem_union_right _ (by simp [H₂])
    have h2_ge := (Convex.mem_polyhedron_iff.mp (extremePoints_subset hu_ext_all)) h₂ h2_mem
    norm_num [h₂, u] at h2_ge

end RankDualityAndDDSurvival

/-! ### 2. Integer Rank Certificate Engine on `NonLocalVec` -/

/-- Canonical enumeration of the $9$ non-local Pauli basis elements in row-major order. -/
@[expose] def nlAt : Fin 9 → NonLocalPauli
  | 0 => pXX | 1 => pXY | 2 => pXZ
  | 3 => pYX | 4 => pYY | 5 => pYZ
  | 6 => pZX | 7 => pZY | 8 => pZZ

/-- Surjectivity of `nlAt`. -/
lemma nlAt_surjective : Function.Surjective nlAt := by
  intro a
  rcases nonLocalPauli_cases a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨5, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨7, rfl⟩
  · exact ⟨8, rfl⟩

/-- Injectivity of `nlAt`. -/
lemma nlAt_injective : Function.Injective nlAt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert h; decide)

/-- Real linear functional on `NonLocalVec` induced by an integer $9$-vector. -/
noncomputable def linOfIntRow (row : Fin 9 → ℤ) : NonLocalVec →ₗ[ℝ] ℝ :=
  ∑ k : Fin 9, (row k : ℝ) • LinearMap.proj (nlAt k)

/-- Coordinate evaluation of `linOfIntRow`. -/
lemma linOfIntRow_apply (row : Fin 9 → ℤ) (y : NonLocalVec) :
    linOfIntRow row y = ∑ k : Fin 9, (row k : ℝ) * y (nlAt k) := by
  simp [linOfIntRow, LinearMap.sum_apply]

/-- Vector in `NonLocalVec` determined by an integer $9$-vector via `nlAt`. -/
noncomputable def vecOfIntRow (z : Fin 9 → ℤ) : NonLocalVec :=
  fun a => ∑ k : Fin 9, if nlAt k = a then (z k : ℝ) else 0

/-- Coordinate evaluation of `vecOfIntRow` at `nlAt k`. -/
lemma vecOfIntRow_nlAt (z : Fin 9 → ℤ) (k : Fin 9) :
    vecOfIntRow z (nlAt k) = (z k : ℝ) := by
  rw [vecOfIntRow, Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    have hne : nlAt j ≠ nlAt k := fun h => hj (nlAt_injective h)
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Exact $9$-coordinate integer dot product. -/
@[expose] def dotInt9 (r z : Fin 9 → ℤ) : ℤ :=
  ∑ k : Fin 9, r k * z k

/-- Evaluation of `linOfIntRow` on `vecOfIntRow` equals the cast integer dot product. -/
lemma linOfIntRow_vecOfIntRow (r z : Fin 9 → ℤ) :
    linOfIntRow r (vecOfIntRow z) = (dotInt9 r z : ℝ) := by
  rw [linOfIntRow_apply, dotInt9, Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [vecOfIntRow_nlAt, Int.cast_mul]

/-- Exact integer linear combination of a list of $9$-vectors. -/
@[expose] def evalIntComb : List (Fin 9 → ℤ) → List ℤ → (Fin 9 → ℤ)
  | [], _, _ => 0
  | _, [], _ => 0
  | r :: rs, c :: cs, k => c * r k + evalIntComb rs cs k

private lemma linOfIntRow_evalIntComb_mem (S : Submodule ℝ (NonLocalVec →ₗ[ℝ] ℝ)) :
    ∀ (rows : List (Fin 9 → ℤ)) (cs : List ℤ),
      (∀ r ∈ rows, linOfIntRow r ∈ S) →
      linOfIntRow (evalIntComb rows cs) ∈ S
  | [], _, _ => by
    have h0 : linOfIntRow (fun _ => 0) = 0 :=
      LinearMap.ext fun y => by simp [linOfIntRow_apply]
    change linOfIntRow (fun _ => 0) ∈ S
    rw [h0]
    exact S.zero_mem
  | x, [], _ => by
    have h0 : linOfIntRow (fun _ => 0) = 0 :=
      LinearMap.ext fun y => by simp [linOfIntRow_apply]
    have hev : evalIntComb x [] = fun _ => 0 := by cases x <;> rfl
    rw [hev, h0]
    exact S.zero_mem
  | r :: rs, c :: cs, hmem => by
    have hsplit : linOfIntRow (evalIntComb (r :: rs) (c :: cs)) =
        (c : ℝ) • linOfIntRow r + linOfIntRow (evalIntComb rs cs) := by
      refine LinearMap.ext fun y => ?_
      simp only [linOfIntRow_apply, evalIntComb, LinearMap.add_apply, LinearMap.smul_apply,
        smul_eq_mul, Int.cast_add, Int.cast_mul, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum, mul_assoc]
    rw [hsplit]
    exact S.add_mem (S.smul_mem _ (hmem r List.mem_cons_self))
      (linOfIntRow_evalIntComb_mem S rs cs fun r' hr' => hmem r' (List.mem_cons_of_mem r hr'))

/-- GCD normalization helper for integer Gaussian elimination steps. -/
@[expose] def reduceIntRow (cs : List ℤ) (v : Fin 9 → ℤ) : List ℤ × (Fin 9 → ℤ) :=
  let g : ℕ := ((List.finRange 9).map v ++ cs).foldl (fun acc x => Nat.gcd acc x.natAbs) 0
  if g ≤ 1 then (cs, v)
  else (cs.map (· / (g : ℤ)), fun k => v k / (g : ℤ))

/-- Single column elimination step tracking integer combination certificates. -/
@[expose] def elimColStep (col : Fin 9)
    (state : List (Fin 9 × List ℤ × (Fin 9 → ℤ)) × List (List ℤ × (Fin 9 → ℤ))) :
    List (Fin 9 × List ℤ × (Fin 9 → ℤ)) × List (List ℤ × (Fin 9 → ℤ)) :=
  let (pivs, pool) := state
  match pool.findIdx? (fun cv => cv.2 col != 0) with
  | none => (pivs, pool)
  | some idx =>
    match pool[idx]? with
    | none => (pivs, pool)
    | some (cp, vp) =>
      let d := vp col
      let elimOne (cv : List ℤ × (Fin 9 → ℤ)) : List ℤ × (Fin 9 → ℤ) :=
        let q := cv.2 col
        if q == 0 then cv
        else
          reduceIntRow (List.zipWith (fun a b => d * a - q * b) cv.1 cp)
            (fun k => d * cv.2 k - q * vp k)
      let pivs' := pivs.map (fun p => (p.1, elimOne p.2)) ++ [(col, reduceIntRow cp vp)]
      let poolRem := (pool.take idx ++ pool.drop (idx + 1)).map elimOne
      (pivs', poolRem)

/-- Compute pivot combination certificates and nullspace vectors for a list of integer rows. -/
@[expose] def intCertOfRows (rows : List (Fin 9 → ℤ)) :
    List (Fin 9 × List ℤ) × List (Fin 9 × (Fin 9 → ℤ)) :=
  let m := rows.length
  let initPool : List (List ℤ × (Fin 9 → ℤ)) :=
    (List.range m).zipWith
      (fun i r => ((List.range m).map (fun j => if i == j then (1 : ℤ) else 0), r)) rows
  let (pivFull, _) := (List.finRange 9).foldl (fun st col => elimColStep col st) ([], initPool)
  let pivCombs : List (Fin 9 × List ℤ) := pivFull.map (fun p => (p.1, p.2.1))
  let pivVecs : List (Fin 9 × (Fin 9 → ℤ)) :=
    pivCombs.map (fun pc => (pc.1, evalIntComb rows pc.2))
  let pivCols : List (Fin 9) := pivCombs.map Prod.fst
  let freeCols : List (Fin 9) := (List.finRange 9).filter (fun c => !pivCols.contains c)
  let bigD : ℤ := pivVecs.foldl (fun acc pv => acc * pv.2 pv.1) 1
  let nullVecs : List (Fin 9 × (Fin 9 → ℤ)) :=
    freeCols.map fun fc =>
      (fc, fun k =>
        if k == fc then bigD
        else match pivVecs.find? (fun pv => pv.1 == k) with
          | some pv => -((bigD / pv.2 pv.1) * pv.2 fc)
          | none => 0)
  (pivCombs, nullVecs)

/-- Boolean certificate checking that `rows` spans an `r`-dimensional subspace of $\mathbb{R}^9$
by exhibiting `r` linearly independent pivot combinations and `9 - r` linearly independent
nullspace vectors. -/
@[expose] def checkIntRank9 (rows : List (Fin 9 → ℤ)) (r : ℕ) : Bool :=
  let (pivCombs, nullVecs) := intCertOfRows rows
  (pivCombs.length == r) &&
  (r + nullVecs.length == 9) &&
  (List.finRange pivCombs.length).all (fun a =>
    let pa := pivCombs[a].1
    let ua := evalIntComb rows pivCombs[a].2
    (List.finRange pivCombs.length).all (fun b =>
      let pb := pivCombs[b].1
      if a.1 == b.1 then ua pa != 0 else ua pb == 0)) &&
  (List.finRange nullVecs.length).all (fun a =>
    let zm := nullVecs[a].2
    rows.all (fun row => dotInt9 row zm == 0) &&
    (List.finRange nullVecs.length).all (fun b =>
      let fn := nullVecs[b].1
      if a.1 == b.1 then zm fn != 0 else zm fn == 0))

/-- Soundness of `checkIntRank9`: if every integer row in `rows` lies in `halfspaceLinSpan S` and
every halfspace functional in `S` is represented in `rows`, then `checkIntRank9 rows r = true`
implies `Module.finrank ℝ (halfspaceLinSpan S) = r`. -/
theorem finrank_halfspaceLinSpan_eq_of_checkIntRank9
    {S : Finset (Convex.AffineHalfspace ℝ NonLocalVec)}
    {rows : List (Fin 9 → ℤ)} {r : ℕ}
    (hrows_in : ∀ row ∈ rows, linOfIntRow row ∈ halfspaceLinSpan S)
    (hS_in : ∀ h ∈ S, ∃ row ∈ rows, h.lin = linOfIntRow row)
    (hcert : checkIntRank9 rows r = true) :
    Module.finrank ℝ (halfspaceLinSpan S) = r := by
  unfold checkIntRank9 at hcert
  dsimp only at hcert
  generalize intCertOfRows rows = pair at hcert
  rcases pair with ⟨pivCombs, nullVecs⟩
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_finRange] at hcert
  rcases hcert with ⟨⟨⟨hlenP, hlenSum⟩, hpivDiag⟩, hnullDiag⟩
  let φ : Fin pivCombs.length → halfspaceLinSpan S := fun a =>
    ⟨linOfIntRow (evalIntComb rows pivCombs[a].2),
      linOfIntRow_evalIntComb_mem (halfspaceLinSpan S) rows pivCombs[a].2 hrows_in⟩
  have hli_φ : LinearIndependent ℝ φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hc_val : (∑ a : Fin pivCombs.length, c a • (φ a).1) = 0 := by
      simpa using congrArg Subtype.val hc
    let pb := pivCombs[b].1
    have hpb : pivCombs[b].1 = pb := rfl
    have hev := DFunLike.congr_fun hc_val (Pi.single (nlAt pb) 1)
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at hev
    have hterm : ∀ a : Fin pivCombs.length,
        c a * (φ a).1 (Pi.single (nlAt pb) 1) =
          if a = b then c b * ((evalIntComb rows pivCombs[b].2 pb : ℤ) : ℝ) else 0 := by
      intro a
      have hsingle : (φ a).1 (Pi.single (nlAt pb) 1) =
          ((evalIntComb rows pivCombs[a].2 pb : ℤ) : ℝ) := by
        change linOfIntRow (evalIntComb rows pivCombs[a].2) (Pi.single (nlAt pb) 1) = _
        rw [linOfIntRow_apply, Finset.sum_eq_single pb]
        · simp
        · intro k _ hk
          have hne : nlAt k ≠ nlAt pb := fun h => hk (nlAt_injective h)
          simp [hne]
        · intro h; exact absurd (Finset.mem_univ pb) h
      rw [hsingle]
      have hd := hpivDiag a trivial b trivial
      by_cases hab : a = b
      · subst hab; simp
      · have hvalne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp only [beq_iff_eq, hvalne, ↓reduceIte] at hd
        rw [hpb] at hd
        simp only [hab, ↓reduceIte, mul_eq_zero, Int.cast_eq_zero]
        exact Or.inr hd
    simp_rw [hterm] at hev
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    have hd_ne : evalIntComb rows pivCombs[b].2 pb ≠ 0 := by
      have hd := hpivDiag b trivial b trivial
      simp only [bne_iff_ne, ↓reduceIte] at hd
      rwa [hpb] at hd
    exact (mul_eq_zero.mp hev).resolve_right (Int.cast_ne_zero.mpr hd_ne)
  have hle_W : r ≤ Module.finrank ℝ (halfspaceLinSpan S) := by
    have hcard := hli_φ.fintype_card_le_finrank
    rwa [Fintype.card_fin, hlenP] at hcard
  let K : Submodule ℝ NonLocalVec := ⨅ h ∈ S, LinearMap.ker h.lin
  let ψ : Fin nullVecs.length → K := fun a =>
    ⟨vecOfIntRow nullVecs[a].2, by
      simp only [K, Submodule.mem_iInf, LinearMap.mem_ker]
      intro h hh
      obtain ⟨row, hrow, hlin⟩ := hS_in h hh
      rw [hlin, linOfIntRow_vecOfIntRow]
      have hz0 : dotInt9 row nullVecs[a].2 = 0 := (hnullDiag a trivial).1 row hrow
      rw [hz0, Int.cast_zero]⟩
  have hli_ψ : LinearIndependent ℝ ψ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc b
    have hc_val : (∑ a : Fin nullVecs.length, c a • (ψ a).1) = 0 := by
      simpa using congrArg Subtype.val hc
    let fb := nullVecs[b].1
    have hfb : nullVecs[b].1 = fb := rfl
    have hev := congrFun hc_val (nlAt fb)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
    have hterm : ∀ a : Fin nullVecs.length,
        c a * (ψ a).1 (nlAt fb) =
          if a = b then c b * (nullVecs[b].2 fb : ℝ) else 0 := by
      intro a
      change c a * vecOfIntRow nullVecs[a].2 (nlAt fb) = _
      rw [vecOfIntRow_nlAt]
      have hd := (hnullDiag a trivial).2 b trivial
      by_cases hab : a = b
      · subst hab; simp
      · have hvalne : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
        simp only [beq_iff_eq, hvalne, ↓reduceIte] at hd
        rw [hfb] at hd
        simp only [hab, ↓reduceIte, mul_eq_zero, Int.cast_eq_zero]
        exact Or.inr hd
    simp_rw [hterm] at hev
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    have hd_ne : nullVecs[b].2 fb ≠ 0 := by
      have hd := (hnullDiag b trivial).2 b trivial
      simp only [bne_iff_ne, ↓reduceIte] at hd
      rwa [hfb] at hd
    exact (mul_eq_zero.mp hev).resolve_right (Int.cast_ne_zero.mpr hd_ne)
  have hle_K : nullVecs.length ≤ Module.finrank ℝ K := by
    have hcard := hli_ψ.fintype_card_le_finrank
    rwa [Fintype.card_fin] at hcard
  have htot := finrank_halfspaceLinSpan_add_finrank_ker S
  rw [finrank_nonLocalVec] at htot
  dsimp only [K] at hle_K
  omega

/-- Computable outcome assignment on `nonLocalIsoSubspace k` from generator bits `c1, c2`. -/
@[expose] def mkNonLocalStabGamma (k : Fin 6) (c1 c2 : ZMod 2) (a : PauliIdx) : ZMod 2 :=
  let g := nonLocalIsoGen k
  if a = g.1 then c1
  else if a = g.2 then c2
  else if a = g.1 + g.2 then c1 + c2 + pauliBeta g.1 g.2
  else 0

private lemma mkStabilizerGamma_nonLocal_eq (k : Fin 6) (c1 c2 : ZMod 2) :
    mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2 = mkNonLocalStabGamma k c1 c2 := by
  ext a
  have hmax := isMaxIsotropic_nonLocalIsoSubspace k
  have hspec := mkStabilizerGamma_spec hmax c1 c2
  obtain ⟨hiso, hg1, hg2, hg12, hsum0, hsum1, hsum2, _⟩ := isoSubspaceGens_spec hmax
  rw [isoSubspaceGens_nonLocal k] at hiso hspec hg1 hg2 hg12 hsum0 hsum1 hsum2
  by_cases ha : a ∈ nonLocalIsoSubspace k
  · have ha4 : a ∈ ({0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
        (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2} : Finset PauliIdx) := by rwa [← hiso]
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
    rcases ha4 with rfl | rfl | rfl | rfl
    · rw [hspec.1]; simp [mkNonLocalStabGamma, hg1.symm, hg2.symm, hsum0.symm]
    · rw [hspec.2.1]; simp [mkNonLocalStabGamma]
    · rw [hspec.2.2.1]; simp [mkNonLocalStabGamma, hg12.symm]
    · rw [hspec.2.2.2.1]; simp [mkNonLocalStabGamma, hsum1, hsum2]
  · rw [hspec.2.2.2.2.2 a ha]
    have ha4 : a ∉ ({0, (nonLocalIsoGen k).1, (nonLocalIsoGen k).2,
        (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2} : Finset PauliIdx) := by rwa [← hiso]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha4
    simp [mkNonLocalStabGamma, ha4.2.1, ha4.2.2.1, ha4.2.2.2]

/-- Construct the `(k, c1, c2)` non-local stabilizer parameter. -/
noncomputable def nonLocalStabParamOf (k : Fin 6) (c1 c2 : ZMod 2) :
    {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} :=
  let hmax := isMaxIsotropic_nonLocalIsoSubspace k
  let hspec := mkStabilizerGamma_spec hmax c1 c2
  ⟨⟨nonLocalIsoSubspace k, mkStabilizerGamma (nonLocalIsoSubspace k) c1 c2,
      hmax, hspec.2.2.2.2.1, hspec.2.2.2.2.2⟩,
    isNonLocalMaxIsotropic_nonLocalIsoSubspace k⟩

/-- Surjectivity of `nonLocalStabParamOf` onto all $24$ non-local stabilizer parameters. -/
lemma nonLocalStabParamOf_surjective :
    Function.Surjective (fun p : Fin 6 × ZMod 2 × ZMod 2 =>
      nonLocalStabParamOf p.1 p.2.1 p.2.2) := by
  rintro ⟨s, hs⟩
  obtain ⟨k, hk⟩ := (mem_nonLocalMaxIsotropicFinset_iff s.I).mp
    ((isNonLocalMaxIsotropic_iff_mem s.I).mp hs)
  refine ⟨(k, s.γ (isoSubspaceGens s.I).1, s.γ (isoSubspaceGens s.I).2), Subtype.ext ?_⟩
  refine StabilizerParam.ext hk (funext fun a => ?_)
  obtain ⟨heq, _, _, _, _, _, _, hω⟩ := isoSubspaceGens_spec s.hI
  set g := isoSubspaceGens s.I
  have h0 : s.γ 0 = 0 := s.hγ.map_zero s.hI.1
  have hg1I : g.1 ∈ s.I := by rw [heq]; simp
  have hg2I : g.2 ∈ s.I := by rw [heq]; simp
  have hsum : s.γ (g.1 + g.2) = s.γ g.1 + s.γ g.2 + pauliBeta g.1 g.2 := by
    have h20 : (2 : ZMod 2) = 0 := rfl
    have h := s.hγ g.1 hg1I g.2 hg2I hω
    rw [h]; ring_nf; simp [h20]
  have hspec := mkStabilizerGamma_spec s.hI (s.γ g.1) (s.γ g.2)
  dsimp only [nonLocalStabParamOf]
  rw [hk]
  by_cases ha : a ∈ s.I
  · have ha4 : a ∈ ({0, g.1, g.2, g.1 + g.2} : Finset PauliIdx) := by simpa [heq] using ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha4
    rcases ha4 with rfl | rfl | rfl | rfl
    · exact hspec.1.trans h0.symm
    · exact hspec.2.1
    · exact hspec.2.2.1
    · exact hspec.2.2.2.1.trans hsum.symm
  · exact (hspec.2.2.2.2.2 a ha).trans (s.hsupp a ha).symm

/-- Integer $9$-row encoding the `(k, c1, c2)` Mermin halfspace linear functional. -/
@[expose] def merminRowInt (k : Fin 6) (c1 c2 : ZMod 2) (idx : Fin 9) : ℤ :=
  let a := (nlAt idx).1
  let g := nonLocalIsoGen k
  if a == g.1 || a == g.2 || a == g.1 + g.2 then
    (-1 : ℤ) ^ (mkNonLocalStabGamma k c1 c2 a).val
  else 0

private lemma nlAt_mem_nonLocalIsoSubspace_iff (k : Fin 6) (idx : Fin 9) :
    (nlAt idx).1 ∈ nonLocalIsoSubspace k ↔
      ((nlAt idx).1 == (nonLocalIsoGen k).1 || (nlAt idx).1 == (nonLocalIsoGen k).2 ||
        (nlAt idx).1 == (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2) = true := by
  have hne0 : (nlAt idx).1 ≠ 0 := by fin_cases idx <;> decide
  rw [nonLocalIsoSubspace_def]
  simp [hne0, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Identification of `(merminHalfspace (nonLocalStabParamOf k c1 c2)).lin` with `linOfIntRow`. -/
lemma merminHalfspace_lin_eq_linOfIntRow (k : Fin 6) (c1 c2 : ZMod 2) :
    (merminHalfspace (nonLocalStabParamOf k c1 c2)).lin =
      linOfIntRow (merminRowInt k c1 c2) := by
  refine LinearMap.ext fun y => ?_
  rw [merminHalfspace_lin_apply, linOfIntRow_apply]
  refine (Finset.sum_bij (fun (idx : Fin 9) _ => nlAt idx)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => nlAt_injective h)
    (fun a _ => ⟨Classical.choose (nlAt_surjective a), Finset.mem_univ _,
      Classical.choose_spec (nlAt_surjective a)⟩)
    (fun idx _ => ?_)).symm
  rw [stabilizerCoeff_def]
  dsimp only [nonLocalStabParamOf, merminRowInt]
  rw [mkStabilizerGamma_nonLocal_eq]
  have hm_iff := nlAt_mem_nonLocalIsoSubspace_iff k idx
  by_cases hm : (nlAt idx).1 ∈ nonLocalIsoSubspace k
  · have hm' := hm_iff.mp hm
    simp [hm, hm']
  · have hm' : ¬ ((nlAt idx).1 == (nonLocalIsoGen k).1 ||
        (nlAt idx).1 == (nonLocalIsoGen k).2 ||
        (nlAt idx).1 == (nonLocalIsoGen k).1 + (nonLocalIsoGen k).2) = true :=
      fun h => hm (hm_iff.mpr h)
    simp [hm, hm']

/-- Integer $9$-vector representing any indexed Mermin vertex in $\mathbb{R}^9$. -/
@[expose] def rawMerminVecInt :
    (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2) → Fin 9 → ℤ
  | (Sum.inl k, c), idx =>
    let a := (nlAt idx).1
    let g := t1BarGens k
    if a == g.1 || a == g.2.1 || a == g.2.2 then (-1 : ℤ) ^ (mkT1BarGamma k c a).val else 0
  | (Sum.inr q, c), idx =>
    let a := (nlAt idx).1
    let r := fin3OtherTwo q.1
    let col := fin3OtherTwo q.2
    if a == (jointNonLocal q.1 q.2).1 ||
        a == (jointNonLocal r.1 col.1).1 ||
        a == (jointNonLocal r.2 col.2).1 ||
        a == (jointNonLocal r.1 col.2).1 ||
        a == (jointNonLocal r.2 col.1).1 then
      (-1 : ℤ) ^ (mkT2BarGamma q.1 q.2 c a).val
    else 0

private lemma nlAt_mem_t1BarCncOf_iff (k : Fin 6) (idx : Fin 9) :
    (nlAt idx).1 ∈ t1BarCncOf k ↔
      ((nlAt idx).1 == (t1BarGens k).1 || (nlAt idx).1 == (t1BarGens k).2.1 ||
        (nlAt idx).1 == (t1BarGens k).2.2) = true := by
  have hne0 : (nlAt idx).1 ≠ 0 := by fin_cases idx <;> decide
  have hset : t1BarCncOf k =
      {0, (t1BarGens k).1, (t1BarGens k).2.1, (t1BarGens k).2.2} := rfl
  rw [hset]
  simp [hne0, Bool.or_eq_true, beq_iff_eq, or_assoc]

private lemma nlAt_mem_t2BarCncOf_iff (i j : Fin 3) (idx : Fin 9) :
    (nlAt idx).1 ∈ t2BarCncOf i j ↔
      let r := fin3OtherTwo i
      let c := fin3OtherTwo j
      ((nlAt idx).1 == (jointNonLocal i j).1 ||
        (nlAt idx).1 == (jointNonLocal r.1 c.1).1 ||
        (nlAt idx).1 == (jointNonLocal r.2 c.2).1 ||
        (nlAt idx).1 == (jointNonLocal r.1 c.2).1 ||
        (nlAt idx).1 == (jointNonLocal r.2 c.1).1) = true := by
  have hne0 : (nlAt idx).1 ≠ 0 := by fin_cases idx <;> decide
  have hset : t2BarCncOf i j =
      {0, (jointNonLocal i j).1,
        (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).1).1,
        (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).2).1,
        (jointNonLocal (fin3OtherTwo i).1 (fin3OtherTwo j).2).1,
        (jointNonLocal (fin3OtherTwo i).2 (fin3OtherTwo j).1).1} := rfl
  rw [hset]
  simp [hne0, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- Identification of `merminVertex` with `vecOfIntRow (rawMerminVecInt _)`. -/
lemma merminVertex_eq_vecOfIntRow
    (r : (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2)) :
    merminVertex (merminVertexParamEquiv.symm r) = vecOfIntRow (rawMerminVecInt r) := by
  ext a
  obtain ⟨idx, rfl⟩ := nlAt_surjective a
  rw [vecOfIntRow_nlAt, merminVertex_apply]
  rcases r with ⟨k | q, c⟩
  · rw [merminVertexParamEquiv_symm_inl_Ω, merminVertexParamEquiv_symm_inl_γ, rawMerminVecInt]
    have hm_iff := nlAt_mem_t1BarCncOf_iff k idx
    by_cases hm : (nlAt idx).1 ∈ t1BarCncOf k
    · have hm' := hm_iff.mp hm
      simp [hm, hm']
    · have hm' : ¬ ((nlAt idx).1 == (t1BarGens k).1 ||
          (nlAt idx).1 == (t1BarGens k).2.1 ||
          (nlAt idx).1 == (t1BarGens k).2.2) = true := fun h => hm (hm_iff.mpr h)
      simp [hm, hm']
  · rw [merminVertexParamEquiv_symm_inr_Ω, merminVertexParamEquiv_symm_inr_γ, rawMerminVecInt]
    have hm_iff := nlAt_mem_t2BarCncOf_iff q.1 q.2 idx
    by_cases hm : (nlAt idx).1 ∈ t2BarCncOf q.1 q.2
    · have hm' := hm_iff.mp hm
      simp [hm, hm']
    · have hm' : ¬ ((nlAt idx).1 == (jointNonLocal q.1 q.2).1 ||
          (nlAt idx).1 == (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).1).1 ||
          (nlAt idx).1 == (jointNonLocal (fin3OtherTwo q.1).2 (fin3OtherTwo q.2).2).1 ||
          (nlAt idx).1 == (jointNonLocal (fin3OtherTwo q.1).1 (fin3OtherTwo q.2).2).1 ||
          (nlAt idx).1 == (jointNonLocal (fin3OtherTwo q.1).2 (fin3OtherTwo q.2).1).1) = true :=
        fun h => hm (hm_iff.mpr h)
      simp [hm, hm']

/-- Explicit list of all $24$ non-local stabilizer parameter triples `(k, c1, c2)`. -/
@[expose] def allMerminTriples : List (Fin 6 × ZMod 2 × ZMod 2) :=
  (List.finRange 6).flatMap fun k =>
    ([0, 1] : List (ZMod 2)).flatMap fun c1 =>
      ([0, 1] : List (ZMod 2)).map fun c2 => (k, c1, c2)

private lemma mem_allMerminTriples (k : Fin 6) (c1 c2 : ZMod 2) :
    (k, c1, c2) ∈ allMerminTriples := by
  fin_cases k <;> rcases zmod2_cases c1 with rfl | rfl <;>
    rcases zmod2_cases c2 with rfl | rfl <;> decide

/-- Integer rows of all Mermin halfspaces simultaneously tight at integer $9$-vectors `v1, v2`. -/
@[expose] def activeMerminRowsForPair (v1 v2 : Fin 9 → ℤ) : List (Fin 9 → ℤ) :=
  (allMerminTriples.filter fun t =>
    (dotInt9 (merminRowInt t.1 t.2.1 t.2.2) v1 == -1) &&
    (dotInt9 (merminRowInt t.1 t.2.1 t.2.2) v2 == -1)).map
    fun t => merminRowInt t.1 t.2.1 t.2.2

/-- Soundness of integer-row rank certification for `jointRank merminHalfspaces` on integer
vectors. -/
theorem jointRank_merminHalfspaces_eq_of_intVecs (v1 v2 : Fin 9 → ℤ) (rk : ℕ)
    (hcert : checkIntRank9 (activeMerminRowsForPair v1 v2) rk = true) :
    jointRank merminHalfspaces (vecOfIntRow v1) (vecOfIntRow v2) = rk := by
  rw [jointRank_def]
  refine finrank_halfspaceLinSpan_eq_of_checkIntRank9 ?_ ?_ hcert
  · intro row hrow
    simp only [activeMerminRowsForPair, List.mem_map, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq] at hrow
    obtain ⟨⟨k, c1, c2⟩, ⟨_, hd1, hd2⟩, rfl⟩ := hrow
    let h := merminHalfspace (nonLocalStabParamOf k c1 c2)
    have hh : h ∈ jointActiveHalfspaces merminHalfspaces (vecOfIntRow v1) (vecOfIntRow v2) := by
      rw [mem_jointActiveHalfspaces_iff]
      refine ⟨(mem_merminHalfspaces_iff h).mpr ⟨_, rfl⟩, ?_, ?_⟩
      · rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_vecOfIntRow,
          hd1]; norm_num
      · rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_vecOfIntRow,
          hd2]; norm_num
    rw [← merminHalfspace_lin_eq_linOfIntRow, halfspaceLinSpan_def]
    exact Submodule.mem_iSup_of_mem h
      (Submodule.mem_iSup_of_mem hh (Submodule.subset_span (Set.mem_singleton h.lin)))
  · intro h hh
    obtain ⟨hm, heq1, heq2⟩ := (mem_jointActiveHalfspaces_iff _ _ _ h).mp hh
    obtain ⟨s, rfl⟩ := (mem_merminHalfspaces_iff h).mp hm
    obtain ⟨⟨k, c1, c2⟩, rfl⟩ := nonLocalStabParamOf_surjective s
    rw [merminHalfspace_rhs, merminHalfspace_lin_eq_linOfIntRow, linOfIntRow_vecOfIntRow]
      at heq1 heq2
    have hd1 : dotInt9 (merminRowInt k c1 c2) v1 = -1 := by exact_mod_cast heq1
    have hd2 : dotInt9 (merminRowInt k c1 c2) v2 = -1 := by exact_mod_cast heq2
    refine ⟨merminRowInt k c1 c2, ?_, merminHalfspace_lin_eq_linOfIntRow k c1 c2⟩
    simp only [activeMerminRowsForPair, List.mem_map, List.mem_filter, Bool.and_eq_true,
      beq_iff_eq]
    exact ⟨(k, c1, c2), ⟨mem_allMerminTriples k c1 c2, hd1, hd2⟩, rfl⟩

private lemma checkIntRank9_t1_0 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 0, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t1_1 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 1, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t1_2 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 2, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t1_3 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 3, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t1_4 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 4, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t1_5 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inl 5, (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_00 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (0, 0), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_01 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (0, 1), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_02 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (0, 2), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_10 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (1, 0), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_11 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (1, 1), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_12 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (1, 2), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_20 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (2, 0), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_21 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (2, 1), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

private lemma checkIntRank9_t2_22 : ∀ g1 g2 g3 : ZMod 2,
    let r := rawMerminVecInt (Sum.inr (2, 2), (g1, g2, g3))
    checkIntRank9 (activeMerminRowsForPair r r) 9 = true := by decide

/-- Every Mermin vertex $v_{(\Omega, \gamma)}$ is an extreme point of the Mermin polytope
$\mathrm{MP}$. -/
theorem merminVertex_mem_extremePoints_merminPolytopeSet (p : MerminVertexParam) :
    merminVertex p ∈ merminPolytopeSet.extremePoints ℝ := by
  have hcert : ∀ r : (Fin 6 ⊕ (Fin 3 × Fin 3)) × (ZMod 2 × ZMod 2 × ZMod 2),
      checkIntRank9 (activeMerminRowsForPair (rawMerminVecInt r) (rawMerminVecInt r)) 9 = true := by
    rintro ⟨k0 | ⟨i0, j0⟩, ⟨g1, g2, g3⟩⟩
    · fin_cases k0
      · exact checkIntRank9_t1_0 g1 g2 g3
      · exact checkIntRank9_t1_1 g1 g2 g3
      · exact checkIntRank9_t1_2 g1 g2 g3
      · exact checkIntRank9_t1_3 g1 g2 g3
      · exact checkIntRank9_t1_4 g1 g2 g3
      · exact checkIntRank9_t1_5 g1 g2 g3
    · fin_cases i0 <;> fin_cases j0
      · exact checkIntRank9_t2_00 g1 g2 g3
      · exact checkIntRank9_t2_01 g1 g2 g3
      · exact checkIntRank9_t2_02 g1 g2 g3
      · exact checkIntRank9_t2_10 g1 g2 g3
      · exact checkIntRank9_t2_11 g1 g2 g3
      · exact checkIntRank9_t2_12 g1 g2 g3
      · exact checkIntRank9_t2_20 g1 g2 g3
      · exact checkIntRank9_t2_21 g1 g2 g3
      · exact checkIntRank9_t2_22 g1 g2 g3
  rw [merminPolytopeSet_def, mem_extremePoints_polyhedron_iff_jointRank_self,
    ← merminPolytopeSet_def, finrank_nonLocalVec]
  refine ⟨merminVertex_mem_merminPolytopeSet p, ?_⟩
  conv_lhs => rw [← merminVertexParamEquiv.symm_apply_apply p, merminVertex_eq_vecOfIntRow]
  exact jointRank_merminHalfspaces_eq_of_intVecs _ _ 9 (hcert (merminVertexParamEquiv p))

/-- All $48$ $\bar T_1$ vertices of $\mathrm{MP}$ are extreme points of $\overline{\mathrm{MP}}$. -/
theorem merminT1VertexFinset_subset_extremePoints_barMPSet :
    (merminT1VertexFinset : Set NonLocalVec) ⊆ barMPSet.extremePoints ℝ := by
  classical
  intro v hv
  obtain ⟨p, _, rfl⟩ := (mem_merminT1VertexFinset_iff v).mp (Finset.mem_coe.mp hv)
  have hmem : merminVertex p ∈ barMPSet := by
    rw [barMPSet_def]
    exact ⟨merminVertex_mem_merminPolytopeSet p, merminT1VertexFinset_subset_barCLSet hv⟩
  rw [barMPSet_eq_polyhedron] at hmem ⊢
  exact Convex.isExtreme_polyhedron_antitone Finset.subset_union_left hmem
    (by simpa [merminPolytopeSet_def] using merminVertex_mem_extremePoints_merminPolytopeSet p)

/-! ### 3. $G$-Equivariance of Joint Rank and Polytope Adjacency -/

private lemma merminHalfspace_lin_cliffordActNonLocal {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I})
    (y : NonLocalVec) :
    (merminHalfspace ⟨cliffordActStabilizer hg s.1,
        (isNonLocalMaxIsotropic_cliffordActStabilizer_iff hg s.1).mpr s.2⟩).lin
      (cliffordActNonLocal g y) = (merminHalfspace s).lin y := by
  have hy : cliffordActNonLocal g y = piProj (cliffordActExpectation g (embedNonLocal y)) := by
    rw [piProj_cliffordActExpectation hg, piProj_embedNonLocal]
  rw [hy, merminHalfspace_lin_piProj]
  have h4 := congrArg Complex.re
    (four_mul_trace_op_mul_stabilizerProjector
      (cliffordActExpectation g (embedNonLocal y)) (cliffordActStabilizer hg s.1))
  have h4' := congrArg Complex.re (four_mul_trace_op_mul_stabilizerProjector (embedNonLocal y) s.1)
  have hH := opOfExpectationVec_isHermitian (embedNonLocal y)
  have hH' : (cliffordActOp g (opOfExpectationVec (embedNonLocal y))).IsHermitian := by
    rw [Matrix.IsHermitian, cliffordActOp_apply, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul]
    have hstar : star g.1 = Matrix.conjTranspose g.1 := rfl
    rw [hstar, Matrix.conjTranspose_conjTranspose, hH.eq, mul_assoc]
  have hunit : star g.1 * g.1 = 1 := by simp
  have htr' : Matrix.trace (cliffordActOp g (opOfExpectationVec (embedNonLocal y))) = 1 := by
    rw [cliffordActOp_apply, mul_assoc, Matrix.trace_mul_comm, mul_assoc, hunit, mul_one,
      trace_opOfExpectationVec]
  have hop : opOfExpectationVec (cliffordActExpectation g (embedNonLocal y)) =
      cliffordActOp g (opOfExpectationVec (embedNonLocal y)) := by
    rw [cliffordActExpectation_eq_expectationVecOfOp,
      opOfExpectationVec_expectationVecOfOp hH' htr']
  have htr_eq :
      Matrix.trace (cliffordActOp g (opOfExpectationVec (embedNonLocal y)) *
        stabilizerProjector (cliffordActStabilizer hg s.1)) =
      Matrix.trace (opOfExpectationVec (embedNonLocal y) * stabilizerProjector s.1) := by
    rw [← cliffordActOp_stabilizerProjector hg s.1, cliffordActOp_apply, cliffordActOp_apply]
    calc Matrix.trace ((g.1 * opOfExpectationVec (embedNonLocal y) * star g.1) *
            (g.1 * stabilizerProjector s.1 * star g.1))
        = Matrix.trace (g.1 * (opOfExpectationVec (embedNonLocal y) *
            ((star g.1 * g.1) * stabilizerProjector s.1)) * star g.1) := by
          simp only [mul_assoc]
      _ = Matrix.trace (g.1 * (opOfExpectationVec (embedNonLocal y) *
            stabilizerProjector s.1) * star g.1) := by
          rw [hunit, one_mul]
      _ = Matrix.trace ((opOfExpectationVec (embedNonLocal y) *
            stabilizerProjector s.1) * (star g.1 * g.1)) := by
          rw [mul_assoc g.1 _ (star g.1), Matrix.trace_mul_comm, mul_assoc]
      _ = Matrix.trace (opOfExpectationVec (embedNonLocal y) * stabilizerProjector s.1) := by
          rw [hunit, mul_one]
  rw [hop, htr_eq] at h4
  have hslin : stabilizerLin s.1 (embedNonLocal y) = (merminHalfspace s).lin y := by
    rw [← merminHalfspace_lin_piProj s (embedNonLocal y), piProj_embedNonLocal]
  rw [hslin] at h4'
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero,
    Complex.add_re, Complex.one_re, Complex.ofReal_re] at h4 h4'
  linarith

/-- Linear equivalence on `NonLocalVec` induced by $g \in G$. -/
noncomputable def cliffordNonLocalLinearEquiv {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) : NonLocalVec ≃ₗ[ℝ] NonLocalVec :=
  LinearEquiv.ofLinearMap (cliffordActNonLocal g) (cliffordActNonLocal g⁻¹)
    (LinearMap.ext (cliffordActNonLocal_apply_inv hg))
    (LinearMap.ext (cliffordActNonLocal_inv_apply hg))

/-- Evaluation of `cliffordNonLocalLinearEquiv` equals `cliffordActNonLocal`. -/
@[simp]
lemma cliffordNonLocalLinearEquiv_apply {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (y : NonLocalVec) :
    cliffordNonLocalLinearEquiv hg y = cliffordActNonLocal g y := by rfl

private lemma ker_merminHalfspace_cliffordActNonLocal {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (x y z : NonLocalVec) :
    cliffordActNonLocal g z ∈
      (⨅ h ∈ jointActiveHalfspaces merminHalfspaces
          (cliffordActNonLocal g x) (cliffordActNonLocal g y),
        LinearMap.ker h.lin : Submodule ℝ NonLocalVec) ↔
      z ∈ (⨅ h ∈ jointActiveHalfspaces merminHalfspaces x y,
        LinearMap.ker h.lin : Submodule ℝ NonLocalVec) := by
  simp only [Submodule.mem_iInf, mem_jointActiveHalfspaces_iff, mem_merminHalfspaces_iff,
    LinearMap.mem_ker, forall_exists_index, forall_apply_eq_imp_iff, and_imp,
    merminHalfspace_rhs]
  constructor
  · intro h s hsx hsy
    let s' : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} :=
      ⟨cliffordActStabilizer hg s.1,
        (isNonLocalMaxIsotropic_cliffordActStabilizer_iff hg s.1).mpr s.2⟩
    have hx' : (merminHalfspace s').lin (cliffordActNonLocal g x) = -1 :=
      (merminHalfspace_lin_cliffordActNonLocal hg s x).trans hsx
    have hy' : (merminHalfspace s').lin (cliffordActNonLocal g y) = -1 :=
      (merminHalfspace_lin_cliffordActNonLocal hg s y).trans hsy
    exact (merminHalfspace_lin_cliffordActNonLocal hg s z).symm.trans (h s' hx' hy')
  · intro h s' hsx' hsy'
    obtain ⟨s0, hs0_eq⟩ := (cliffordActStabilizer_bijective hg).2 s'.1
    have hs0_nl : IsNonLocalMaxIsotropic s0.I :=
      (isNonLocalMaxIsotropic_cliffordActStabilizer_iff hg s0).mp (hs0_eq.symm ▸ s'.2)
    let s : {s : StabilizerParam // IsNonLocalMaxIsotropic s.I} := ⟨s0, hs0_nl⟩
    have hs'_eq : s' = ⟨cliffordActStabilizer hg s.1,
        (isNonLocalMaxIsotropic_cliffordActStabilizer_iff hg s.1).mpr s.2⟩ :=
      Subtype.ext hs0_eq.symm
    rw [hs'_eq] at hsx' hsy' ⊢
    rw [merminHalfspace_lin_cliffordActNonLocal hg s] at hsx' hsy' ⊢
    exact h s hsx' hsy'

/-- Invariance of `jointRank merminHalfspaces` under the symmetry group $G$. -/
theorem jointRank_merminHalfspaces_cliffordActNonLocal {g : Matrix.unitaryGroup Qubit2Idx ℂ}
    (hg : g ∈ localCliffordGroup) (x y : NonLocalVec) :
    jointRank merminHalfspaces (cliffordActNonLocal g x) (cliffordActNonLocal g y) =
      jointRank merminHalfspaces x y := by
  let K1 : Submodule ℝ NonLocalVec :=
    ⨅ h ∈ jointActiveHalfspaces merminHalfspaces x y, LinearMap.ker h.lin
  let K2 : Submodule ℝ NonLocalVec :=
    ⨅ h ∈ jointActiveHalfspaces merminHalfspaces
      (cliffordActNonLocal g x) (cliffordActNonLocal g y), LinearMap.ker h.lin
  have hmap : K1.map (cliffordNonLocalLinearEquiv hg).toLinearMap = K2 := by
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, cliffordNonLocalLinearEquiv_apply]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (ker_merminHalfspace_cliffordActNonLocal hg x y z).mpr hz
    · intro hw
      refine ⟨cliffordActNonLocal g⁻¹ w, ?_, cliffordActNonLocal_apply_inv hg w⟩
      have heq := cliffordActNonLocal_apply_inv hg w
      exact (ker_merminHalfspace_cliffordActNonLocal hg x y (cliffordActNonLocal g⁻¹ w)).mp
        (heq.symm ▸ hw)
  have hfk : Module.finrank ℝ K1 = Module.finrank ℝ K2 := by
    rw [← hmap]
    exact (K1.equivMapOfInjective _ (cliffordNonLocalLinearEquiv hg).injective).finrank_eq
  have hr1 := jointRank_add_finrank_ker merminHalfspaces x y
  have hr2 := jointRank_add_finrank_ker merminHalfspaces
    (cliffordActNonLocal g x) (cliffordActNonLocal g y)
  dsimp only [K1, K2] at hfk
  omega

/-- Invariance of `IsPolytopeNeighbor merminHalfspaces` under $G$. -/
theorem isPolytopeNeighbor_merminHalfspaces_cliffordActNonLocal_iff
    {g : Matrix.unitaryGroup Qubit2Idx ℂ} (hg : g ∈ localCliffordGroup) (v w : NonLocalVec) :
    IsPolytopeNeighbor merminHalfspaces (cliffordActNonLocal g v) (cliffordActNonLocal g w) ↔
      IsPolytopeNeighbor merminHalfspaces v w := by
  rw [isPolytopeNeighbor_iff, isPolytopeNeighbor_iff]
  simp_rw [mem_extremePoints_polyhedron_iff_jointRank_self, ← merminPolytopeSet_def,
    cliffordActNonLocal_mem_merminPolytopeSet_iff hg,
    jointRank_merminHalfspaces_cliffordActNonLocal hg]

end Papers.arxiv_2312_10734
