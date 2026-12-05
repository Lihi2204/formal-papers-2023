module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seonwoo Kim, Federico Sau, "Spectral gap of
   the symmetric inclusion process", arXiv:2303.16607, https://arxiv.org/abs/2303.16607, DOI:
   https://doi.org/10.1214/24-aap2085. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_16607.SIPBounds
public import Papers.arxiv_2303_16607.BEPSpectral

import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Spectral Gap of the Brownian Energy Process and Main Comparison Theorems

Formalization of Sections 1.2 and 4 of Kim and Sau (arXiv:2303.16607) under standard Lean
axioms: definition and spectral/variational characterizations of the Brownian energy process
spectral gap $\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$ on $L^2(\Delta_V, \pi)$, comparison bounds
between $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha)$, $\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$, and
$\mathrm{gap}_{\mathrm{RW}}(G, \alpha)$, the universal spectral gap inequalities (Theorem 1.3),
the Aldous-type spectral gap identity for $\alpha_{\min} \ge 1$, a concrete connected-graph
counterexample refuting the mixed-degree simplex uniqueness step in the proof of Lemma 4.2, and
joint intended-domain non-vacuity witnesses on asymmetric 3-vertex graphs.

## Main declarations

* `gapBEP`, `gapBEP_def`, `gapBEP_apply`, `gapBEP_nonneg`, `gapBEP_eq_zero_of_subsingleton`:
  spectral gap of $\mathrm{BEP}(G, \alpha)$ on $L^2(\Delta_V, \pi)$ and basic properties.
* `gapBEP_le_of_nonconst_eigenfunction`, `gapBEP_le_of_pos_eigenfunction`,
  `gapBEP_eq_sInf_pos_eigenvalues`, `gapBEP_eq_sInf_rayleigh`:
  eigenfunction upper bounds, positive-eigenvalue characterization on connected graphs, and
  variational Rayleigh-quotient formula on $\{1\}^\perp$.
* `gapBEP_le_gapRW`, `gapSIP_le_gapBEP`, `min_one_alphaMin_mul_gapRW_le_gapBEP`:
  sandwich inequalities $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) \le
  \mathrm{gap}_{\mathrm{BEP}}(G, \alpha) \le \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$ and universal
  lower bound.
* `spectral_gap_BEP`, `spectral_gap_BEP_of_connected`, `aldous_identity_BEP`,
  `aldous_identity_BEP_of_connected`, `gapBEP_pos`:
  Theorem 1.3, the Aldous-type identity for $\mathrm{BEP}(G, \alpha)$, and strict positivity.
* `erratum_lemma42_mixed_degree_counterexample`:
  explicit nonconstant eigenfunction counterexample on connected $K_2$ with $\alpha \equiv 1$
  demonstrating failure of termwise mixed-degree vanishing on $\Delta_V$.
* `witness_fin3_aldous_regime`, `witness_fin3_subunit_regime`:
  concrete asymmetric intended-domain witnesses on `Fin 3` in both regimes $\alpha_{\min} \ge 1$
  and $0 < \alpha_{\min} < 1$.
-/

public section

noncomputable section

open MeasureTheory Submodule
open scoped BigOperators InnerProductSpace LinearPMap

namespace Papers.arxiv_2303_16607

/-! ### 1. Definition and basic properties of `gapBEP` -/

section GapBEPBasics

/-- Spectral gap $\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$ of the Brownian energy process
$\mathrm{BEP}(G, \alpha)$, defined as the infimum of eigenvalues of the self-adjoint negative
generator $-\mathcal{L}$ (`bepNegL2Op c α`) on $L^2(\Delta_V, \pi)$ associated with nonconstant
eigenfunctions (`u ∉ Submodule.span ℝ {constOneL2 α}`). -/
def gapBEP {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) : ℝ :=
  sInf {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
    (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
    bepNegL2Op c α u = lam • (u : bepL2 α)}

/-- Definitional expansion of `gapBEP`. -/
theorem gapBEP_def {V : Type*} [Fintype V] :
    gapBEP (V := V) = fun c α ↦
      sInf {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
        (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
        bepNegL2Op c α u = lam • (u : bepL2 α)} := by
  unfold gapBEP; rfl

/-- Evaluation formula for `gapBEP`. -/
@[simp]
theorem gapBEP_apply {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    gapBEP c α = sInf {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepNegL2Op c α u = lam • (u : bepL2 α)} := by
  unfold gapBEP; rfl

/-- The constant-one vector `constOneL2 α` lies in `(bepNegL2Op c α).domain`. -/
theorem constOneL2_mem_bepNegL2Op_domain {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    constOneL2 α ∈ (bepNegL2Op c α).domain := by
  rw [constOneL2_def]
  exact polyToL2_mem_bepNegL2Op_domain c α 1

/-- `bepNegL2Op c α` vanishes on any scalar multiple of `constOneL2 α` without connectivity
assumptions. -/
theorem bepNegL2Op_eq_zero_of_mem_span_constOneL2 {V : Type*} [Fintype V] {c : V → V → ℝ}
    {α : V → ℝ} (u : (bepNegL2Op c α).domain)
    (hu : (u : bepL2 α) ∈ Submodule.span ℝ {constOneL2 α}) :
    bepNegL2Op c α u = 0 := by
  rw [Submodule.mem_span_singleton] at hu
  obtain ⟨r, hr⟩ := hu
  have hu_poly : (u : bepL2 α) = polyToL2 α (MvPolynomial.C r) := by
    rw [polyToL2_C, ← constOneL2_def, hr]
  have hu_eq : u = ⟨polyToL2 α (MvPolynomial.C r),
      polyToL2_mem_bepNegL2Op_domain c α (MvPolynomial.C r)⟩ := Subtype.ext hu_poly
  rw [hu_eq, bepNegL2Op_apply_polyToL2, bepPolyOp_C, neg_zero, map_zero]

/-- `bepNegL2Op c α` annihilates `constOneL2 α`. -/
theorem bepNegL2Op_constOneL2 {V : Type*} [Fintype V] (c : V → V → ℝ) (α : V → ℝ) :
    bepNegL2Op c α ⟨constOneL2 α, constOneL2_mem_bepNegL2Op_domain c α⟩ = 0 :=
  bepNegL2Op_eq_zero_of_mem_span_constOneL2 _ (Submodule.subset_span rfl)

/-- Every eigenvalue of `bepNegL2Op c α` associated with a nonzero eigenvector is nonnegative
when edge weights are nonnegative and site weights are positive. -/
theorem eigenvalue_bepNegL2Op_nonneg {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) {lam : ℝ}
    {u : (bepNegL2Op c α).domain} (hu : (u : bepL2 α) ≠ 0)
    (hev : bepNegL2Op c α u = lam • (u : bepL2 α)) :
    0 ≤ lam := by
  have hnn := (isNonnegative_bepNegL2Op hc_nonneg hα).inner_nonneg_real u
  rw [hev, inner_smul_right, real_inner_self_eq_norm_sq] at hnn
  have hpos : 0 < ‖(u : bepL2 α)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  nlinarith

private theorem bddBelow_bepNonconstEigenvalues {V : Type*} [Fintype V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    BddBelow {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepNegL2Op c α u = lam • (u : bepL2 α)} :=
  ⟨0, fun _ ⟨_, hu_nc, hev⟩ ↦
    eigenvalue_bepNegL2Op_nonneg hc_nonneg hα (fun h0 ↦ hu_nc (h0 ▸ Submodule.zero_mem _)) hev⟩

/-- Nonnegativity of `gapBEP c α` for nonnegative edge weights and positive site weights. -/
theorem gapBEP_nonneg {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    0 ≤ gapBEP c α := by
  rw [gapBEP_def]
  exact Real.sInf_nonneg fun _ ⟨_, hu_nc, hev⟩ ↦
    eigenvalue_bepNegL2Op_nonneg hc_nonneg hα (fun h0 ↦ hu_nc (h0 ▸ Submodule.zero_mem _)) hev

/-- On a subsingleton vertex set, every $L^2(\Delta_V, \pi)$ class is constant, so
`gapBEP c α = 0`. -/
theorem gapBEP_eq_zero_of_subsingleton {V : Type*} [Fintype V] [Subsingleton V]
    (c : V → V → ℝ) (α : V → ℝ) :
    gapBEP c α = 0 := by
  have hall_const : ∀ w : bepL2 α, w ∈ Submodule.span ℝ {constOneL2 α} := by
    by_cases hvalid : Nonempty V ∧ ∀ x : V, 0 < α x
    · obtain ⟨⟨x₀⟩, hα⟩ := hvalid
      have hrange_le : LinearMap.range (polyToL2 α) ≤ Submodule.span ℝ {constOneL2 α} := by
        rintro _ ⟨p, rfl⟩
        let r : ℝ := MvPolynomial.eval (fun _ : V ↦ (1 : ℝ)) p
        have hp_eq : polyToL2 α p = polyToL2 α (MvPolynomial.C r) := by
          refine (polyToL2_eq_iff_eq_on_simplexSet hα p (MvPolynomial.C r)).mpr fun ζ hζ ↦ ?_
          have hsum := ((mem_simplexSet_iff ζ).mp hζ).2
          have hζx₀ : ζ x₀ = 1 := by
            rwa [Finset.sum_eq_single x₀
              (fun y _ hy ↦ absurd (Subsingleton.elim y x₀) hy)
              (fun h ↦ absurd (Finset.mem_univ x₀) h)] at hsum
          have hζ_one : (ζ : V → ℝ) = fun _ ↦ 1 :=
            funext fun x ↦ (congrArg (ζ : V → ℝ) (Subsingleton.elim x x₀)).trans hζx₀
          simp [r, hζ_one]
        rw [hp_eq, polyToL2_C, ← constOneL2_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      have hclosed : _root_.IsClosed (Submodule.span ℝ {constOneL2 α} : Set (bepL2 α)) := by
        rw [← polyDegSubmodule_zero_eq_span]
        exact Submodule.isClosed_of_finiteDimensional (polyDegSubmodule α 0)
      intro w
      exact hclosed.closure_subset_iff.mpr hrange_le (dense_range_polyToL2 α w)
    · intro w
      have hw0 : w = 0 := by
        apply MeasureTheory.Lp.ext
        rw [Filter.EventuallyEq, MeasureTheory.ae_iff]
        exact (congrArg (fun ν : Measure (EuclideanSpace ℝ V) ↦
          ν {a | ¬ (w : EuclideanSpace ℝ V → ℝ) a =
            ((0 : bepL2 α) : EuclideanSpace ℝ V → ℝ) a})
          (TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid hvalid)).trans (by simp)
      exact hw0 ▸ Submodule.zero_mem _
  rw [gapBEP_def]
  dsimp only
  have hempty : {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepNegL2Op c α u = lam • (u : bepL2 α)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨u, hu_nc, _⟩ ↦ hu_nc (hall_const (u : bepL2 α))
  rw [hempty, Real.sInf_empty]

/-- Any nonconstant eigenfunction of `bepNegL2Op c α` yields an upper bound on `gapBEP c α`. -/
theorem gapBEP_le_of_nonconst_eigenfunction {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) {lam : ℝ}
    {u : (bepNegL2Op c α).domain} (hu : (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α})
    (hev : bepNegL2Op c α u = lam • (u : bepL2 α)) :
    gapBEP c α ≤ lam := by
  rw [gapBEP_def]
  exact csInf_le (bddBelow_bepNonconstEigenvalues hc_nonneg hα) ⟨u, hu, hev⟩

/-- Any nonzero eigenfunction of `bepNegL2Op c α` with strictly positive eigenvalue yields an
upper bound on `gapBEP c α`. -/
theorem gapBEP_le_of_pos_eigenfunction {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) {lam : ℝ} (hlam : 0 < lam)
    {u : (bepNegL2Op c α).domain} (hu : (u : bepL2 α) ≠ 0)
    (hev : bepNegL2Op c α u = lam • (u : bepL2 α)) :
    gapBEP c α ≤ lam := by
  refine gapBEP_le_of_nonconst_eigenfunction hc_nonneg hα (fun hmem ↦ ?_) hev
  have h0 := bepNegL2Op_eq_zero_of_mem_span_constOneL2 u hmem
  rw [hev] at h0
  exact hu ((smul_eq_zero.mp h0).resolve_left hlam.ne')

/-- On a connected graph with nonnegative edge weights and positive site weights, every
nonconstant eigenfunction of `bepNegL2Op c α` has strictly positive eigenvalue. -/
theorem pos_of_bepNegL2Op_nonconst_eigenfunction {V : Type*} [Fintype V] {c : V → V → ℝ}
    {α : V → ℝ} (hG : (supportGraph c).Connected) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) {lam : ℝ} {u : (bepNegL2Op c α).domain}
    (hu : (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α})
    (hev : bepNegL2Op c α u = lam • (u : bepL2 α)) :
    0 < lam := by
  have hge : 0 ≤ lam :=
    eigenvalue_bepNegL2Op_nonneg hc_nonneg hα (fun h0 ↦ hu (h0 ▸ Submodule.zero_mem _)) hev
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  rw [← h0, zero_smul] at hev
  exact hu ((bepNegL2Op_eq_zero_iff hG hc_nonneg hα u).mp hev)

end GapBEPBasics

/-! ### 2. Spectral and variational Rayleigh-quotient characterizations of `gapBEP` -/

section GapBEPCharacterizations

/-- On a connected graph with nonnegative edge weights and positive site weights, `gapBEP c α`
equals the infimum of all strictly positive eigenvalues of `bepNegL2Op c α` on $L^2(\Delta_V, \pi)$
(matching the definition in Section 1.2 of Kim and Sau). -/
theorem gapBEP_eq_sInf_pos_eigenvalues {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) :
    gapBEP c α = sInf {lam : ℝ | 0 < lam ∧ ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ≠ 0 ∧ bepNegL2Op c α u = lam • (u : bepL2 α)} := by
  rw [gapBEP_def]
  dsimp only
  congr 1
  ext lam
  constructor
  · rintro ⟨u, hu_nc, hev⟩
    exact ⟨pos_of_bepNegL2Op_nonconst_eigenfunction hG hc_nonneg hα hu_nc hev,
      u, fun h0 ↦ hu_nc (h0 ▸ Submodule.zero_mem _), hev⟩
  · rintro ⟨hlam, u, hu_ne, hev⟩
    refine ⟨u, fun hmem ↦ ?_, hev⟩
    have h0 := bepNegL2Op_eq_zero_of_mem_span_constOneL2 u hmem
    rw [hev] at h0
    exact hu_ne ((smul_eq_zero.mp h0).resolve_left hlam.ne')

private theorem nonempty_bepNonconstEigenvalues {V : Type*} [Fintype V] [Nontrivial V]
    (c : V → V → ℝ) {α : V → ℝ} (hα : ∀ x : V, 0 < α x) :
    {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepNegL2Op c α u = lam • (u : bepL2 α)}.Nonempty := by
  classical
  obtain ⟨b, lam, hb_piece, hev_cl, _, _, _, _, _⟩ :=
    exists_degree_hilbertBasis_bepNegL2Op c hα
  obtain ⟨x, y, hxy⟩ := exists_pair_ne V
  let ψ : V → ℝ := fun z ↦ if z = x then 1 else 0
  have hψ_nc : ∃ a d : V, ψ a ≠ ψ d := ⟨x, y, by simp [ψ, hxy.symm]⟩
  have hlift_nc := bepLiftPsiL2_notMem_span_constOneL2 hα hψ_nc
  have hex_pos_deg : ∃ p : BepEigenIndex α, 1 ≤ p.1 := by
    by_contra! hall
    have hall0 : ∀ p : BepEigenIndex α, p.1 = 0 := fun p ↦ Nat.lt_one_iff.mp (hall p)
    have hclosed : _root_.IsClosed (Submodule.span ℝ {constOneL2 α} : Set (bepL2 α)) := by
      rw [← polyDegSubmodule_zero_eq_span]
      exact Submodule.isClosed_of_finiteDimensional (polyDegSubmodule α 0)
    refine hlift_nc (hclosed.mem_of_tendsto (b.hasSum_repr (bepLiftPsiL2 α ψ))
      (Filter.Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun p _ ↦ ?_))
    have hmem0 : b p ∈ Submodule.span ℝ {constOneL2 α} := by
      rw [← polyDegSubmodule_zero_eq_span, ← bepOrthPiece_zero]
      exact hall0 p ▸ hb_piece p
    exact Submodule.smul_mem _ _ hmem0
  obtain ⟨p₀, hp₀⟩ := hex_pos_deg
  obtain ⟨hp₀_dom, hOp₀⟩ := hev_cl p₀
  refine ⟨lam p₀, ⟨b p₀, hp₀_dom⟩, fun hmem ↦ ?_, hOp₀⟩
  have horth : b p₀ ∈ (polyDegSubmodule α 0)ᗮ :=
    bepOrthPiece_le_orthogonal_zero α hp₀ (hb_piece p₀)
  rw [← polyDegSubmodule_zero_eq_span] at hmem
  have hzero : ⟪b p₀, b p₀⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal (polyDegSubmodule α 0) (b p₀)).mp horth (b p₀) hmem
  rw [real_inner_self_eq_norm_sq, b.orthonormal.1 p₀] at hzero
  norm_num at hzero

/-- **Variational Rayleigh-quotient characterization of `gapBEP`.** On a nontrivial finite vertex
set with nonnegative edge weights and positive site weights, `gapBEP c α` equals the infimum of
the Rayleigh quotient $\langle u, -\mathcal{L} u \rangle_{L^2(\pi)} / \|u\|_{L^2(\pi)}^2$ over all
nonzero $u \in \mathcal{D}(-\mathcal{L})$ orthogonal to `constOneL2 α`. -/
theorem gapBEP_eq_sInf_rayleigh {V : Type*} [Fintype V] [Nontrivial V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    gapBEP c α = sInf {r : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ≠ 0 ∧ ⟪constOneL2 α, (u : bepL2 α)⟫_ℝ = 0 ∧
      r = ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ / ‖(u : bepL2 α)‖ ^ 2} := by
  let E : Set ℝ := {lam : ℝ | ∃ u : (bepNegL2Op c α).domain,
    (u : bepL2 α) ∉ Submodule.span ℝ {constOneL2 α} ∧
    bepNegL2Op c α u = lam • (u : bepL2 α)}
  let R : Set ℝ := {r : ℝ | ∃ u : (bepNegL2Op c α).domain,
    (u : bepL2 α) ≠ 0 ∧ ⟪constOneL2 α, (u : bepL2 α)⟫_ℝ = 0 ∧
    r = ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ / ‖(u : bepL2 α)‖ ^ 2}
  have hE_ne : E.Nonempty := nonempty_bepNonconstEigenvalues c hα
  have hER : E ⊆ R := by
    rintro lam ⟨u, hu_nc, hev⟩
    let c₀ : ℝ := ⟪constOneL2 α, (u : bepL2 α)⟫_ℝ
    let oneDom : (bepNegL2Op c α).domain :=
      ⟨constOneL2 α, constOneL2_mem_bepNegL2Op_domain c α⟩
    let v : (bepNegL2Op c α).domain := u - c₀ • oneDom
    have hv_coe : (v : bepL2 α) = (u : bepL2 α) - c₀ • constOneL2 α := rfl
    have hv_ne : (v : bepL2 α) ≠ 0 := fun h0 ↦ hu_nc <| by
      have hu_eq : (u : bepL2 α) = c₀ • constOneL2 α := sub_eq_zero.mp (hv_coe ▸ h0)
      rw [hu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    have hnorm1 : ⟪constOneL2 α, constOneL2 α⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_constOneL2 hα, one_pow]
    have hv_orth : ⟪constOneL2 α, (v : bepL2 α)⟫_ℝ = 0 := by
      rw [hv_coe, inner_sub_right, inner_smul_right, hnorm1, mul_one]
      exact sub_self c₀
    have hv_op : bepNegL2Op c α v = lam • (u : bepL2 α) := by
      change bepNegL2Op c α (u - c₀ • oneDom) = _
      rw [(bepNegL2Op c α).map_sub, (bepNegL2Op c α).map_smul, bepNegL2Op_constOneL2,
        smul_zero, sub_zero, hev]
    have hv_inner : ⟪(v : bepL2 α), bepNegL2Op c α v⟫_ℝ = lam * ‖(v : bepL2 α)‖ ^ 2 := by
      have hu_split : (u : bepL2 α) = (v : bepL2 α) + c₀ • constOneL2 α := by
        rw [hv_coe, sub_add_cancel]
      rw [hv_op, hu_split, inner_smul_right, inner_add_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_comm (constOneL2 α) (v : bepL2 α), hv_orth,
        mul_zero, add_zero]
    have hv_sq_ne : ‖(v : bepL2 α)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    exact ⟨v, hv_ne, hv_orth, by rw [hv_inner, mul_div_cancel_right₀ _ hv_sq_ne]⟩
  have hR_ge : ∀ r ∈ R, gapBEP c α ≤ r := by
    rintro _ ⟨u, hu_ne, hu_orth, rfl⟩
    obtain ⟨b, lam, hb_piece, hev_cl, _, _, _, _, hhasSum⟩ :=
      exists_degree_hilbertBasis_bepNegL2Op c hα
    have hhas_norm : HasSum (fun p : BepEigenIndex α ↦ (b.repr (u : bepL2 α) p) ^ 2)
        (‖(u : bepL2 α)‖ ^ 2) := by
      have hraw := (innerSL ℝ (u : bepL2 α)).hasSum (b.hasSum_repr (u : bepL2 α))
      have hlim : (innerSL ℝ (u : bepL2 α)) (u : bepL2 α) = ‖(u : bepL2 α)‖ ^ 2 :=
        real_inner_self_eq_norm_sq (u : bepL2 α)
      have hterm : (fun p : BepEigenIndex α ↦
          (innerSL ℝ (u : bepL2 α)) (b.repr (u : bepL2 α) p • b p)) =
          fun p ↦ (b.repr (u : bepL2 α) p) ^ 2 := by
        ext p
        change ⟪(u : bepL2 α), b.repr (u : bepL2 α) p • b p⟫_ℝ = _
        rw [inner_smul_right, real_inner_comm (b p) (u : bepL2 α), b.repr_apply_apply]
        ring
      rwa [hlim, hterm] at hraw
    have hterm_le : ∀ p : BepEigenIndex α,
        gapBEP c α * (b.repr (u : bepL2 α) p) ^ 2 ≤
          lam p * (b.repr (u : bepL2 α) p) ^ 2 := by
      intro p
      by_cases hp0 : p.1 = 0
      · have hmem0 : b p ∈ Submodule.span ℝ {constOneL2 α} := by
          rw [← polyDegSubmodule_zero_eq_span, ← bepOrthPiece_zero]
          exact hp0 ▸ hb_piece p
        rw [Submodule.mem_span_singleton] at hmem0
        obtain ⟨s, hs⟩ := hmem0
        have hrepr0 : b.repr (u : bepL2 α) p = 0 := by
          rw [b.repr_apply_apply, ← hs, inner_smul_left, RCLike.conj_to_real, hu_orth, mul_zero]
        simp [hrepr0]
      · have hp1 : 1 ≤ p.1 := Nat.pos_of_ne_zero hp0
        obtain ⟨hp_dom, hOp⟩ := hev_cl p
        have hbp_nc : b p ∉ Submodule.span ℝ {constOneL2 α} := fun hmem ↦ by
          have horth : b p ∈ (polyDegSubmodule α 0)ᗮ :=
            bepOrthPiece_le_orthogonal_zero α hp1 (hb_piece p)
          rw [← polyDegSubmodule_zero_eq_span] at hmem
          have h0 : ⟪b p, b p⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal (polyDegSubmodule α 0) (b p)).mp horth (b p) hmem
          rw [real_inner_self_eq_norm_sq, b.orthonormal.1 p] at h0
          norm_num at h0
        exact mul_le_mul_of_nonneg_right
          (gapBEP_le_of_nonconst_eigenfunction hc_nonneg hα hbp_nc hOp) (sq_nonneg _)
    have hsum_le : gapBEP c α * ‖(u : bepL2 α)‖ ^ 2 ≤ ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ :=
      hasSum_le hterm_le (hhas_norm.mul_left (gapBEP c α)) (hhasSum u)
    exact (le_div_iff₀ (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))).mpr hsum_le
  have hR_ne : R.Nonempty := hE_ne.mono hER
  have hR_bdd : BddBelow R := ⟨gapBEP c α, hR_ge⟩
  change gapBEP c α = sInf R
  refine le_antisymm (le_csInf hR_ne hR_ge) ?_
  rw [gapBEP_def]
  exact le_csInf hE_ne fun lam hlam ↦ csInf_le hR_bdd (hER hlam)

/-- Orthogonal-complement submodule formulation of `gapBEP_eq_sInf_rayleigh` on
`(Submodule.span ℝ {constOneL2 α})ᗮ`. -/
theorem gapBEP_eq_sInf_rayleigh_orthogonal {V : Type*} [Fintype V] [Nontrivial V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    gapBEP c α = sInf {r : ℝ | ∃ u : (bepNegL2Op c α).domain,
      (u : bepL2 α) ≠ 0 ∧ (u : bepL2 α) ∈ (Submodule.span ℝ {constOneL2 α})ᗮ ∧
      r = ⟪(u : bepL2 α), bepNegL2Op c α u⟫_ℝ / ‖(u : bepL2 α)‖ ^ 2} := by
  rw [gapBEP_eq_sInf_rayleigh hc_nonneg hα]
  congr 1
  ext r
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [Submodule.mem_orthogonal]
  constructor
  · intro h0 w hw
    rw [Submodule.mem_span_singleton] at hw
    obtain ⟨s, rfl⟩ := hw
    rw [inner_smul_left, RCLike.conj_to_real, h0, mul_zero]
  · intro horth
    exact horth (constOneL2 α) (Submodule.subset_span rfl)

end GapBEPCharacterizations

/-! ### 3. Comparison bounds, Theorem 1.3, Aldous-type identity, and positivity -/

section MainBEPTheorems

/-- On a disconnected graph with symmetric nonnegative edge weights and positive site weights,
`gapRW c α = 0`. -/
theorem gapRW_eq_zero_of_not_connected {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hnot : ¬ (supportGraph c).Connected) (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    gapRW c α = 0 := by
  classical
  have hnot_pre : ¬ (supportGraph c).Preconnected := fun hp ↦ hnot ⟨hp⟩
  unfold SimpleGraph.Preconnected at hnot_pre
  push Not at hnot_pre
  obtain ⟨a, b, hab⟩ := hnot_pre
  let f : V → ℝ := fun z ↦ if (supportGraph c).Reachable a z then 1 else 0
  have hf_nc : ∃ x y : V, f x ≠ f y := ⟨a, b, by simp [f, hab]⟩
  have hdir0 : revDirichletForm (rwRate c α) (rwProb α) f = 0 := by
    rw [revDirichletForm_eq_half_sum (rwProb_detailed_balance hc_symm)]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_)
    by_cases hxy : x = y
    · subst hxy; simp
    · by_cases hcxy : c x y = 0
      · simp [rwRate_apply, hcxy]
      · have hcxy_pos : 0 < c x y := lt_of_le_of_ne (hc_nonneg x y) (Ne.symm hcxy)
        have hadj : (supportGraph c).Adj x y :=
          (supportGraph_adj c x y).mpr ⟨hxy, hcxy_pos, hc_symm x y ▸ hcxy_pos⟩
        have hreach : (supportGraph c).Reachable a x ↔ (supportGraph c).Reachable a y :=
          ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
        have hfeq : f x = f y := by simp [f, hreach]
        simp [hfeq]
  have hle : gapRW c α ≤ 0 := by
    have hdiv := revSpectralGap_le_div (isReversibleRate_rwRate hc_symm hc_nonneg hα) hf_nc
    rwa [← gapRW_apply, hdir0, zero_div] at hdiv
  exact le_antisymm hle (gapRW_nonneg hc_symm hc_nonneg hα)

/-- **Upper bound on $\mathrm{gap}_{\mathrm{BEP}}$ via Lemma 4.1:** for any finite nonempty
weighted graph with symmetric nonnegative edge weights and positive site weights,
$\mathrm{gap}_{\mathrm{BEP}}(G, \alpha) \le \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem gapBEP_le_gapRW {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) :
    gapBEP c α ≤ gapRW c α := by
  by_cases hnt : Nontrivial V
  · obtain ⟨ψ, _, hψ_nc, _, hψ_eig⟩ :=
      exists_eigenfunction_revSpectralGap (isReversibleRate_rwRate hc_symm hc_nonneg hα)
    have hψ_rw : rwGen c α ψ = (-gapRW c α) • ψ := by
      ext x
      have hx := congrFun hψ_eig x
      simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← rwGen_eq_jumpGenerator,
        ← gapRW_apply] at hx ⊢
      linarith
    exact gapBEP_le_of_nonconst_eigenfunction hc_nonneg hα
      (bepLiftPsiL2_notMem_span_constOneL2 hα hψ_nc)
      (bepNegL2Op_bepLiftPsiL2 hc_symm α hψ_rw)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [gapBEP_eq_zero_of_subsingleton, gapRW_eq_zero_of_subsingleton]

/-- **Universal comparison $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$ via Lemma 4.2:** every nonconstant eigenfunction of
$-\mathcal{L}$ transfers to a nonconstant eigenfunction of some $-L_k$ ($k \ge 1$), bounding
$\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$ below by $\mathrm{gap}_{\mathrm{SIP}}(G, \alpha)$. -/
theorem gapSIP_le_gapBEP {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V] {c : V → V → ℝ}
    {α : V → ℝ} (hc_symm : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) :
    gapSIP c α ≤ gapBEP c α := by
  by_cases hnt : Nontrivial V
  · by_cases hG : (supportGraph c).Connected
    · rw [gapBEP_def]
      refine le_csInf (nonempty_bepNonconstEigenvalues c hα) fun lam ⟨u, hu_nc, hev⟩ ↦ ?_
      have hlam : 0 < lam :=
        pos_of_bepNegL2Op_nonconst_eigenfunction hG hc_nonneg hα hu_nc hev
      have hu_ne : (u : bepL2 α) ≠ 0 := fun h0 ↦ hu_nc (h0 ▸ Submodule.zero_mem _)
      obtain ⟨k, hk1, g, _, hg_nc, hg_ev⟩ :=
        exists_sipGen_eigenfunction_of_bepNegL2Op_eigenfunction hc_symm hα hlam hu_ne hev
      have hg_neg : -ProbabilityTheory.jumpGenerator (sipRate c α k) g = lam • g := by
        ext η
        have hη := congrFun hg_ev η
        simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← sipGen_eq_jumpGenerator] at hη ⊢
        linarith
      have hk_le : gapSIPk c α k ≤ lam := by
        rw [gapSIPk_apply]
        exact revSpectralGap_le_eigenvalue_of_nonconst
          (isReversibleRate_sipRate k hc_symm hc_nonneg hα) hg_nc hg_neg
      by_cases hk2 : 2 ≤ k
      · exact (gapSIP_le_gapSIPk hc_symm hc_nonneg hα hk2).trans hk_le
      · have hk_eq : k = 1 := by omega
        subst hk_eq
        rw [gapSIPk_one_eq_gapRW c hα] at hk_le
        exact (gapSIP_le_gapRW hc_symm hc_nonneg hα).trans hk_le
    · have hrw0 : gapRW c α = 0 := gapRW_eq_zero_of_not_connected hG hc_symm hc_nonneg hα
      have hsip0 : gapSIP c α ≤ 0 := hrw0 ▸ gapSIP_le_gapRW hc_symm hc_nonneg hα
      exact hsip0.trans (gapBEP_nonneg hc_nonneg hα)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [gapSIP_eq_zero_of_subsingleton, gapBEP_eq_zero_of_subsingleton]

/-- **Universal lower bound on $\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$:**
$(1 \wedge \alpha_{\min})\, \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$. -/
theorem min_one_alphaMin_mul_gapRW_le_gapBEP {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    min 1 (alphaMin α) * gapRW c α ≤ gapBEP c α := by
  classical
  exact (spectral_gap_SIP hc_symm hc_nonneg hα).1.trans (gapSIP_le_gapBEP hc_symm hc_nonneg hα)

/-- **Theorem 1.3 (`th:spectral-gap-BEP`):** universal upper and lower bounds for the spectral gap
of the Brownian energy process on any finite nonempty weighted graph:
$(1 \wedge \alpha_{\min})\, \mathrm{gap}_{\mathrm{RW}}(G, \alpha) \le
\mathrm{gap}_{\mathrm{BEP}}(G, \alpha) \le \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem spectral_gap_BEP {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) :
    min 1 (alphaMin α) * gapRW c α ≤ gapBEP c α ∧ gapBEP c α ≤ gapRW c α :=
  ⟨min_one_alphaMin_mul_gapRW_le_gapBEP hc_symm hc_nonneg hα,
    gapBEP_le_gapRW hc_symm hc_nonneg hα⟩

/-- Connected-graph specialization of Theorem 1.3 (`th:spectral-gap-BEP`), deriving `[Nonempty V]`
directly from `(supportGraph c).Connected`. -/
theorem spectral_gap_BEP_of_connected {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    have : Nonempty V := hG.nonempty
    min 1 (alphaMin α) * gapRW c α ≤ gapBEP c α ∧ gapBEP c α ≤ gapRW c α := by
  have : Nonempty V := hG.nonempty
  exact spectral_gap_BEP hc_symm hc_nonneg hα

/-- **Aldous-type spectral gap identity for BEP (`eq:aldous-identity-BEP`):** when
$\alpha_{\min} \ge 1$,
$\mathrm{gap}_{\mathrm{BEP}}(G, \alpha) = \mathrm{gap}_{\mathrm{RW}}(G, \alpha)$. -/
theorem aldous_identity_BEP {V : Type*} [Fintype V] [Nonempty V] {c : V → V → ℝ} {α : V → ℝ}
    (hc_symm : ∀ x y : V, c x y = c y x) (hc_nonneg : ∀ x y : V, 0 ≤ c x y)
    (hα : ∀ x : V, 0 < α x) (hmin : 1 ≤ alphaMin α) :
    gapBEP c α = gapRW c α := by
  obtain ⟨hlo, hhi⟩ := spectral_gap_BEP hc_symm hc_nonneg hα
  rw [min_eq_left hmin, one_mul] at hlo
  exact le_antisymm hhi hlo

/-- Connected-graph specialization of the Aldous-type spectral gap identity for BEP
(`eq:aldous-identity-BEP`). -/
theorem aldous_identity_BEP_of_connected {V : Type*} [Fintype V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) (hmin : ∀ x : V, 1 ≤ α x) :
    gapBEP c α = gapRW c α := by
  have : Nonempty V := hG.nonempty
  exact aldous_identity_BEP hc_symm hc_nonneg hα (le_alphaMin hmin)

/-- Attainment of `gapBEP c α` by a lifted first-degree eigenfunction `bepLiftPsiL2 α ψ` when
$\alpha_{\min} \ge 1$ on a nontrivial vertex set. -/
theorem exists_eigenfunction_gapBEP_of_one_le_alphaMin {V : Type*} [Fintype V] [Nontrivial V]
    {c : V → V → ℝ} {α : V → ℝ} (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) (hmin : 1 ≤ alphaMin α) :
    ∃ ψ : V → ℝ, (∃ x y : V, ψ x ≠ ψ y) ∧
      bepLiftPsiL2 α ψ ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepNegL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepNegL2Op_domain c α ψ⟩ =
        gapBEP c α • bepLiftPsiL2 α ψ := by
  obtain ⟨ψ, _, hψ_nc, _, hψ_eig⟩ :=
    exists_eigenfunction_revSpectralGap (isReversibleRate_rwRate hc_symm hc_nonneg hα)
  have hψ_rw : rwGen c α ψ = (-gapBEP c α) • ψ := by
    rw [aldous_identity_BEP hc_symm hc_nonneg hα hmin]
    ext x
    have hx := congrFun hψ_eig x
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, ← rwGen_eq_jumpGenerator,
      ← gapRW_apply] at hx ⊢
    linarith
  exact ⟨ψ, hψ_nc, bepLiftPsiL2_notMem_span_constOneL2 hα hψ_nc,
    bepNegL2Op_bepLiftPsiL2 hc_symm α hψ_rw⟩

/-- Strict positivity of $\mathrm{gap}_{\mathrm{BEP}}(G, \alpha)$ on any connected graph with at
least two vertices, symmetric nonnegative edge weights, and positive site weights. -/
theorem gapBEP_pos {V : Type*} [Fintype V] [Nontrivial V] {c : V → V → ℝ} {α : V → ℝ}
    (hG : (supportGraph c).Connected) (hc_symm : ∀ x y : V, c x y = c y x)
    (hc_nonneg : ∀ x y : V, 0 ≤ c x y) (hα : ∀ x : V, 0 < α x) :
    0 < gapBEP c α := by
  have hmin_pos : 0 < min 1 (alphaMin α) := lt_min zero_lt_one (alphaMin_pos hα)
  have hrw_pos : 0 < gapRW c α := gapRW_pos hG hc_symm hc_nonneg hα
  exact (mul_pos hmin_pos hrw_pos).trans_le
    (min_one_alphaMin_mul_gapRW_le_gapBEP hc_symm hc_nonneg hα)

end MainBEPTheorems

/-! ### 4. Counterexample for the mixed-degree step in the proof of Lemma 4.2 -/

section ErratumCounterexample

/-- **Counterexample to the mixed-degree simplex uniqueness step in the proof of Lemma 4.2.**
On the connected two-vertex graph $K_2$ (`V = Fin 2`, unit off-diagonal edge weights, unit site
weights $\alpha \equiv 1$), the nonconstant linear eigenfunction $f(\zeta) = \zeta_0 - \zeta_1$
(`bepLiftPsi ψ` with $\psi = (1, -1)$) satisfies $\mathcal{L} f = -2 f$ (`lam = 2 > 0`) and admits
the mixed-degree Poisson expansion $f(\zeta) = \Lambda_0 g_0(\zeta) + \Lambda_1 g_1(\zeta)$ for
all $\zeta \in \Delta_{\mathrm{Fin}\,2}$, so
$\sum_{\ell=0}^1 \Lambda_\ell (L_\ell g_\ell + 2 g_\ell)(\zeta) = 0$ for all
$\zeta \in \Delta_{\mathrm{Fin}\,2}$, yet neither $L_0 g_0 + 2 g_0$ nor $L_1 g_1 + 2 g_1$
vanishes. (Lemma 4.2 itself remains true via simplex homogenization to top degree `k`, proved in
`exists_sipGen_eigenfunction_of_bepL2Op_eigenfunction`.) -/
theorem erratum_lemma42_mixed_degree_counterexample :
    ∃ (c : Fin 2 → Fin 2 → ℝ) (α ψ : Fin 2 → ℝ)
      (g₀ : Xi (Fin 2) 0 → ℝ) (g₁ : Xi (Fin 2) 1 → ℝ),
      (supportGraph c).Connected ∧
      (∀ x y : Fin 2, c x y = c y x) ∧
      (∀ x y : Fin 2, 0 ≤ c x y) ∧
      (∀ x : Fin 2, 0 < α x) ∧
      bepLiftPsiL2 α ψ ∉ Submodule.span ℝ {constOneL2 α} ∧
      bepL2Op c α ⟨bepLiftPsiL2 α ψ, bepLiftPsiL2_mem_bepL2Op_domain c α ψ⟩ =
        (-2 : ℝ) • bepLiftPsiL2 α ψ ∧
      (∀ ζ ∈ simplexSet (Fin 2),
        bepLiftPsi ψ ζ = bepLambda (Fin 2) 0 g₀ ζ + bepLambda (Fin 2) 1 g₁ ζ) ∧
      (∀ ζ ∈ simplexSet (Fin 2),
        bepLambda (Fin 2) 0 (sipGen c α 0 g₀ + (2 : ℝ) • g₀) ζ +
          bepLambda (Fin 2) 1 (sipGen c α 1 g₁ + (2 : ℝ) • g₁) ζ = 0) ∧
      sipGen c α 0 g₀ + (2 : ℝ) • g₀ ≠ 0 ∧
      sipGen c α 1 g₁ + (2 : ℝ) • g₁ ≠ 0 := by
  let c : Fin 2 → Fin 2 → ℝ := fun x y ↦ if x = y then 0 else 1
  let α : Fin 2 → ℝ := fun _ ↦ 1
  let ψ : Fin 2 → ℝ := fun x ↦ if x = 0 then 1 else -1
  let g₀ : Xi (Fin 2) 0 → ℝ := fun _ ↦ 1
  let g₁ : Xi (Fin 2) 1 → ℝ := fun ξ ↦ ψ (equivXiOne ξ) - 1
  have hc_symm : ∀ x y : Fin 2, c x y = c y x := fun x y ↦ by
    by_cases h : x = y <;> simp [c, h, eq_comm]
  have hc_nonneg : ∀ x y : Fin 2, 0 ≤ c x y := fun x y ↦ by
    by_cases h : x = y <;> simp [c, h]
  have hα : ∀ x : Fin 2, 0 < α x := fun _ ↦ zero_lt_one
  have hG : (supportGraph c).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable
        ((supportGraph_adj c x y).mpr ⟨hxy, by simp [c, hxy], by simp [c, Ne.symm hxy]⟩)
  have hrw : rwGen c α ψ = (-2 : ℝ) • ψ := by
    ext x
    rw [rwGen_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two]
    fin_cases x <;> norm_num [c, α, ψ]
  have h0_eq : sipGen c α 0 g₀ + (2 : ℝ) • g₀ = fun _ ↦ 2 := by
    ext η
    simp [g₀, sipGen_zero]
  have h1_eq : sipGen c α 1 g₁ + (2 : ℝ) • g₁ = fun _ ↦ -2 := by
    ext ξ
    have hsg : sipGen c α 1 g₁ ξ = rwGen c α ψ (equivXiOne ξ) := by
      conv_lhs => rw [← singleSite_equivXiOne ξ]
      rw [sipGen_one_eq_rwGen, rwGen_apply, rwGen_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      simp only [g₁, equivXiOne_singleSite]
      ring
    have hrw_x : rwGen c α ψ (equivXiOne ξ) = -2 * ψ (equivXiOne ξ) := by
      simpa only [Pi.smul_apply, smul_eq_mul] using congrFun hrw (equivXiOne ξ)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsg, hrw_x, g₁]
    ring
  refine ⟨c, α, ψ, g₀, g₁, hG, hc_symm, hc_nonneg, hα,
    bepLiftPsiL2_notMem_span_constOneL2 hα ⟨0, 1, by norm_num [ψ]⟩,
    bepL2Op_bepLiftPsiL2 hc_symm α hrw, ?_, ?_, ?_, ?_⟩
  · intro ζ hζ
    have hsum : ∑ x : Fin 2, ζ x = 1 := ((mem_simplexSet_iff ζ).mp hζ).2
    have hsplit : g₁ = (fun ξ : Xi (Fin 2) 1 ↦ ψ (equivXiOne ξ)) - fun _ ↦ 1 := rfl
    rw [hsplit, map_sub, Pi.sub_apply, bepLambda_one_on_simplex 0 hsum,
      bepLambda_one_on_simplex 1 hsum, ← bepLiftPsi_eq_bepLambda ψ]
    norm_num
  · intro ζ hζ
    have hsum : ∑ x : Fin 2, ζ x = 1 := ((mem_simplexSet_iff ζ).mp hζ).2
    rw [h0_eq, h1_eq, bepLambda_const, bepLambda_const, hsum]
    norm_num
  · intro h0
    have hev := congrFun h0 default
    rw [h0_eq] at hev
    norm_num at hev
  · intro h1
    have hev := congrFun h1 (singleSite 0 1)
    rw [h1_eq] at hev
    norm_num at hev

end ErratumCounterexample

/-! ### 5. Joint intended-domain non-vacuity witnesses on `Fin 3` -/

section NonVacuityWitnesses

private theorem fin3_asym_weights_connected :
    let c : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = y then 0 else ((x.val + y.val : ℕ) : ℝ)
    (supportGraph c).Connected ∧
      (∀ x y : Fin 3, c x y = c y x) ∧
      (∀ x y : Fin 3, 0 ≤ c x y) ∧
      c 0 1 = 1 ∧ c 0 2 = 2 ∧ c 1 2 = 3 := by
  intro c
  have hc_symm : ∀ x y : Fin 3, c x y = c y x := fun x y ↦ by
    by_cases h : x = y <;> simp [c, h, eq_comm, add_comm]
  have hc_nonneg : ∀ x y : Fin 3, 0 ≤ c x y := fun x y ↦ by
    by_cases h : x = y
    · simp [c, h]
    · simp only [c, h, ↓reduceIte]; positivity
  have hc_pos : ∀ x y : Fin 3, x ≠ y → 0 < c x y := fun x y hxy ↦ by
    have hpos_nat : 0 < x.val + y.val := by
      by_contra h0
      have hx0 : x.val = 0 := by omega
      have hy0 : y.val = 0 := by omega
      exact hxy (Fin.ext (hx0.trans hy0.symm))
    simp only [c, hxy, ↓reduceIte]
    exact Nat.cast_pos.mpr hpos_nat
  have hG : (supportGraph c).Connected := by
    refine ⟨fun x y ↦ ?_⟩
    by_cases hxy : x = y
    · subst hxy; exact SimpleGraph.Reachable.refl x
    · exact SimpleGraph.Adj.reachable
        ((supportGraph_adj c x y).mpr ⟨hxy, hc_pos x y hxy, hc_pos y x (Ne.symm hxy)⟩)
  exact ⟨hG, hc_symm, hc_nonneg, by norm_num [c], by norm_num [c], by norm_num [c]⟩

/-- **Joint intended-domain witness in the Aldous regime ($\alpha_{\min} \ge 1$) on `Fin 3`.**
Exhibits an asymmetric 3-vertex weighted graph (`c = 1, 2, 3`) and non-uniform site weights
$\alpha = (1, 2, 3)$ simultaneously inhabiting all hypotheses of `spectral_gap_SIP_of_connected`,
`aldous_identity_SIP_of_connected`, `spectral_gap_BEP_of_connected`, and
`aldous_identity_BEP_of_connected` with strictly positive equal spectral gaps
$0 < \mathrm{gap}_{\mathrm{SIP}} = \mathrm{gap}_{\mathrm{BEP}} = \mathrm{gap}_{\mathrm{RW}}$. -/
theorem witness_fin3_aldous_regime :
    ∃ (c : Fin 3 → Fin 3 → ℝ) (α : Fin 3 → ℝ),
      (supportGraph c).Connected ∧
      (∀ x y : Fin 3, c x y = c y x) ∧
      (∀ x y : Fin 3, 0 ≤ c x y) ∧
      (∀ x : Fin 3, 0 < α x) ∧
      (∀ x : Fin 3, 1 ≤ α x) ∧
      alphaMin α = 1 ∧
      (∃ x y : Fin 3, α x ≠ α y) ∧
      0 < gapRW c α ∧
      0 < gapSIP c α ∧
      0 < gapBEP c α ∧
      gapSIP c α = gapRW c α ∧
      gapBEP c α = gapRW c α := by
  let c : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = y then 0 else ((x.val + y.val : ℕ) : ℝ)
  let α : Fin 3 → ℝ := fun i ↦ (i.val : ℝ) + 1
  obtain ⟨hG, hc_symm, hc_nonneg, _, _, _⟩ := fin3_asym_weights_connected
  have hα_pos : ∀ x : Fin 3, 0 < α x := fun x ↦ by dsimp only [α]; positivity
  have hα_ge : ∀ x : Fin 3, 1 ≤ α x := fun x ↦ by
    dsimp only [α]; linarith [(Nat.cast_nonneg x.val : (0 : ℝ) ≤ x.val)]
  have hmin_eq : alphaMin α = 1 :=
    le_antisymm ((alphaMin_le α 0).trans_eq (by norm_num [α])) (le_alphaMin hα_ge)
  have hrw_pos : 0 < gapRW c α := gapRW_pos hG hc_symm hc_nonneg hα_pos
  have hsip_eq : gapSIP c α = gapRW c α :=
    aldous_identity_SIP_of_connected hG hc_symm hc_nonneg hα_pos hα_ge
  have hbep_eq : gapBEP c α = gapRW c α :=
    aldous_identity_BEP_of_connected hG hc_symm hc_nonneg hα_pos hα_ge
  have _ := spectral_gap_SIP_of_connected hG hc_symm hc_nonneg hα_pos
  have _ := spectral_gap_BEP_of_connected hG hc_symm hc_nonneg hα_pos
  exact ⟨c, α, hG, hc_symm, hc_nonneg, hα_pos, hα_ge, hmin_eq,
    ⟨0, 1, by norm_num [α]⟩, hrw_pos, hsip_eq ▸ hrw_pos, hbep_eq ▸ hrw_pos, hsip_eq, hbep_eq⟩

/-- **Joint intended-domain witness in the sub-unit regime ($0 < \alpha_{\min} < 1$) on `Fin 3`.**
Exhibits an asymmetric 3-vertex weighted graph (`c = 1, 2, 3`) and mixed site weights
$\alpha = (1/2, 1, 3/2)$ ($\alpha_{\min} = 1/2 \in (0, 1)$) simultaneously inhabiting all
hypotheses of `spectral_gap_SIP_of_connected` and `spectral_gap_BEP_of_connected` with strictly
positive $\mathrm{gap}_{\mathrm{RW}}$, $\mathrm{gap}_{\mathrm{SIP}}$, and
$\mathrm{gap}_{\mathrm{BEP}}$. -/
theorem witness_fin3_subunit_regime :
    ∃ (c : Fin 3 → Fin 3 → ℝ) (α : Fin 3 → ℝ),
      (supportGraph c).Connected ∧
      (∀ x y : Fin 3, c x y = c y x) ∧
      (∀ x y : Fin 3, 0 ≤ c x y) ∧
      (∀ x : Fin 3, 0 < α x) ∧
      alphaMin α = 1 / 2 ∧
      0 < alphaMin α ∧
      alphaMin α < 1 ∧
      0 < gapRW c α ∧
      0 < gapSIP c α ∧
      0 < gapBEP c α ∧
      (1 / 2 : ℝ) * gapRW c α ≤ gapSIP c α ∧
      gapSIP c α ≤ gapBEP c α ∧
      gapBEP c α ≤ gapRW c α := by
  let c : Fin 3 → Fin 3 → ℝ := fun x y ↦ if x = y then 0 else ((x.val + y.val : ℕ) : ℝ)
  let α : Fin 3 → ℝ := fun i ↦ ((i.val : ℝ) + 1) / 2
  obtain ⟨hG, hc_symm, hc_nonneg, _, _, _⟩ := fin3_asym_weights_connected
  have hα_pos : ∀ x : Fin 3, 0 < α x := fun x ↦ by dsimp only [α]; positivity
  have hα_ge : ∀ x : Fin 3, 1 / 2 ≤ α x := fun x ↦ by
    dsimp only [α]; linarith [(Nat.cast_nonneg x.val : (0 : ℝ) ≤ x.val)]
  have hmin_eq : alphaMin α = 1 / 2 :=
    le_antisymm ((alphaMin_le α 0).trans_eq (by norm_num [α])) (le_alphaMin hα_ge)
  have hrw_pos : 0 < gapRW c α := gapRW_pos hG hc_symm hc_nonneg hα_pos
  obtain ⟨hsip_lo, _⟩ := spectral_gap_SIP_of_connected hG hc_symm hc_nonneg hα_pos
  obtain ⟨_, hbep_hi⟩ := spectral_gap_BEP_of_connected hG hc_symm hc_nonneg hα_pos
  rw [hmin_eq, min_eq_right (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hsip_lo
  have hsip_pos : 0 < gapSIP c α := (mul_pos (by norm_num) hrw_pos).trans_le hsip_lo
  have hbep_pos : 0 < gapBEP c α := gapBEP_pos hG hc_symm hc_nonneg hα_pos
  exact ⟨c, α, hG, hc_symm, hc_nonneg, hα_pos, hmin_eq,
    by rw [hmin_eq]; norm_num, by rw [hmin_eq]; norm_num,
    hrw_pos, hsip_pos, hbep_pos, hsip_lo,
    gapSIP_le_gapBEP hc_symm hc_nonneg hα_pos, hbep_hi⟩

end NonVacuityWitnesses

end Papers.arxiv_2303_16607

end
