module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Physics Claire Kluber, "Trotterization in
   Quantum Theory", arXiv:2310.13296 (v1), https://arxiv.org/abs/2310.13296. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnboundedOperator.Multiplication
public import PaperLib.Analysis.UnboundedOperator.EssentialSelfAdjoint
public import Papers.arxiv_2310_13296.TrotterFormula
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Errata Counterexamples and Unbounded Non-Vacuity Witness

Provides genuine-carrier counterexamples on the complex Hilbert space
$\ell^2(\mathbb{N}, \mathbb{C})$ (`lp (fun _ : ℕ => ℂ) 2`) showing that the hypothesis
"$S + T$ is self-adjoint" omitted from the Claim (`main.tex:178`) and the assertion "the sum of
two self-adjoint operators is self-adjoint" in the proof (`main.tex:198`) are false for unbounded
self-adjoint operators:

1. `Papers.«arxiv-2310.13296».exists_selfAdjoint_add_not_isClosed_not_isSelfAdjoint`: taking
   $S$ to be the unbounded number operator $(Sx)_n = n x_n$ and $T = -S$, both $S$ and $T$ are
   self-adjoint and $D(S + T) = D(S)$ is dense, yet $S + T$ is neither closed nor self-adjoint
   (so no Stone unitary group has generator $-i(S + T)$).
2. `Papers.«arxiv-2310.13296».exists_selfAdjoint_add_not_dense_not_isEssentiallySelfAdjoint`:
   taking $T = R_v S R_v$ for the Householder reflection $R_v$ across $v^\perp$ with
   $v_n = (n + 1)^{-1} \in \ell^2(\mathbb{N}) \setminus D(S)$, both $S$ and $T$ are self-adjoint,
   yet $D(S + T) = D(S) \cap D(T) \subseteq \{v\}^\perp$ is not even dense, so $S + T$ is neither
   self-adjoint nor essentially self-adjoint.
3. `Papers.«arxiv-2310.13296».exists_unbounded_noncommuting_trotter_witness`: intended-domain
   non-vacuity witness showing that the repaired Trotter Product Formula hypotheses are jointly
   inhabited by two genuinely unbounded, noncommuting self-adjoint operators on
   $\ell^2(\mathbb{N}, \mathbb{C})$.
-/

public section

namespace Papers.arxiv_2310_13296

open scoped InnerProductSpace Topology
open Filter MeasureTheory

noncomputable section

/-- The canonical infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N}, \mathbb{C})$. -/
abbrev L2Nat : Type := lp (fun _ : ℕ => ℂ) 2

/-- The unbounded self-adjoint number operator $(Sx)_n = n x_n$ on
$\ell^2(\mathbb{N}, \mathbb{C})$. -/
def numberOp : L2Nat →ₗ.[ℂ] L2Nat :=
  lpDiagonalOp (fun n : ℕ => (n : ℂ))

/-- The number operator is self-adjoint. -/
theorem numberOp_isSelfAdjoint : IsSelfAdjoint numberOp :=
  isSelfAdjoint_lpDiagonalOp_nat

/-- The harmonic sequence $v_n = (n + 1)^{-1}$ in $\ell^2(\mathbb{N}, \mathbb{C})$. -/
def harmonicVec : L2Nat :=
  ⟨fun n : ℕ => ((n + 1 : ℂ)⁻¹), by
    change Memℓp (fun n : ℕ => ((n + 1 : ℂ)⁻¹)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
    simp only [ENNReal.toReal_ofNat, norm_inv]
    have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (2 : ℕ))⁻¹) := by
      have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (2 : ℕ))⁻¹) := by
        simp [Real.summable_nat_pow_inv]
      simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h1
    refine hsum.congr fun n => ?_
    have hnorm : ‖(n : ℂ) + 1‖ = (n + 1 : ℝ) := by
      rw [show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rw [hnorm, Real.rpow_two, inv_pow]⟩

/-- The harmonic sequence is nonzero (`harmonicVec 0 = 1 ≠ 0`). -/
theorem harmonicVec_ne_zero : harmonicVec ≠ 0 := by
  intro h
  have h0 := congrFun (congrArg (fun x : L2Nat => (x : ℕ → ℂ)) h) 0
  simp [harmonicVec] at h0

/-- The harmonic sequence does not belong to `numberOp.domain`. -/
theorem harmonicVec_not_mem_numberOp_domain : harmonicVec ∉ numberOp.domain := by
  rw [numberOp, lpDiagonalOp_domain, mem_lpDiagonalOpDomain_iff_summable]
  intro hsum
  have hlim : Tendsto (fun n : ℕ => ‖(n : ℂ)‖ ^ 2 * ‖harmonicVec n‖ ^ 2) atTop (𝓝 (0 : ℝ)) :=
    hsum.tendsto_atTop_zero
  have hterm : ∀ n : ℕ, ‖(n : ℂ)‖ ^ 2 * ‖harmonicVec n‖ ^ 2 = ((n : ℝ) / (n + 1 : ℝ)) ^ 2 := by
    intro n
    have hn1 : ‖harmonicVec n‖ = (n + 1 : ℝ)⁻¹ := by
      change ‖((n : ℂ) + 1)⁻¹‖ = (n + 1 : ℝ)⁻¹
      rw [norm_inv, show (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [Complex.norm_natCast, hn1, div_eq_mul_inv, mul_pow]
  have hlim1 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1 : ℝ)) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    have hrat : Tendsto (fun n : ℕ => (n : ℝ) / (n + 1 : ℝ)) atTop (𝓝 (1 : ℝ)) := by
      have hrewrite : ∀ n : ℕ, (n : ℝ) / (n + 1 : ℝ) = 1 - 1 / (n + 1 : ℝ) := by
        intro n
        have hpos : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      simp_rw [hrewrite]
      have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub h0
    simpa using hrat.pow 2
  have hlim0 : Tendsto (fun n : ℕ => ((n : ℝ) / (n + 1 : ℝ)) ^ 2) atTop (𝓝 (0 : ℝ)) :=
    hlim.congr hterm
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim0 hlim1
  norm_num at h01

/-- **Errata Counterexample 1** (`main.tex:178, 198`): on $\ell^2(\mathbb{N}, \mathbb{C})$,
taking $S$ to be the number operator and $T = -S$, both $S$ and $T$ are self-adjoint and
$D(S + T) = D(S)$ is dense, yet $S + T$ is neither closed nor self-adjoint (and hence does not
generate a Stone unitary group). -/
theorem exists_selfAdjoint_add_not_isClosed_not_isSelfAdjoint :
    ∃ S T : L2Nat →ₗ.[ℂ] L2Nat,
      IsSelfAdjoint S ∧ IsSelfAdjoint T ∧
      Dense ((S + T).domain : Set L2Nat) ∧
      ¬ (S + T).IsClosed ∧
      ¬ IsSelfAdjoint (S + T) ∧
      ¬ ∃ (U : TauCeti.Semigroups.StronglyContinuousGroup L2Nat) (hU : U.IsUnitary),
          U.complexGenerator hU = (-Complex.I) • (S + T) := by
  let S : L2Nat →ₗ.[ℂ] L2Nat := numberOp
  let T : L2Nat →ₗ.[ℂ] L2Nat := lpDiagonalOp (fun n : ℕ => ((-(n : ℝ) : ℝ) : ℂ))
  have hS : IsSelfAdjoint S := numberOp_isSelfAdjoint
  have hT : IsSelfAdjoint T := isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ => -(n : ℝ))
  have hdom : (S + T).domain = numberOp.domain := by
    ext x
    simp only [LinearPMap.add_domain, Submodule.mem_inf, S, T, numberOp, lpDiagonalOp_domain,
      mem_lpDiagonalOpDomain_iff_summable]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, ?_⟩
      simpa [norm_neg] using hx
  have hdense : Dense ((S + T).domain : Set L2Nat) := by
    rw [hdom]
    exact lpDiagonalOp_denseDomain _
  have hzero : ∀ x : (S + T).domain, (S + T) x = 0 := by
    intro x
    ext n
    have hadd : (S + T) x = S ⟨(x : L2Nat), x.property.1⟩ + T ⟨(x : L2Nat), x.property.2⟩ := rfl
    rw [hadd]
    change lpDiagonalOp (fun k : ℕ => (k : ℂ)) ⟨(x : L2Nat), x.property.1⟩ n +
      lpDiagonalOp (fun k : ℕ => ((-(k : ℝ) : ℝ) : ℂ)) ⟨(x : L2Nat), x.property.2⟩ n = 0
    rw [lpDiagonalOp_apply, lpDiagonalOp_apply]
    simp
  have hnotClosed : ¬ (S + T).IsClosed := by
    intro hcl
    have hcl_graph : IsClosed ((S + T).graph : Set (L2Nat × L2Nat)) := hcl
    have hmem_closure :
        (harmonicVec, (0 : L2Nat)) ∈ closure ((S + T).graph : Set (L2Nat × L2Nat)) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨y, hy_dom, hy_dist⟩ :=
        Metric.mem_closure_iff.mp (hdense harmonicVec) ε hε
      refine ⟨(y, 0), ?_, ?_⟩
      · exact (LinearPMap.mem_graph_iff (S + T)).mpr ⟨⟨y, hy_dom⟩, rfl, hzero ⟨y, hy_dom⟩⟩
      · simpa [Prod.dist_eq] using hy_dist
    have hmem_graph : (harmonicVec, (0 : L2Nat)) ∈ (S + T).graph :=
      hcl_graph.closure_subset hmem_closure
    have hmem_dom : harmonicVec ∈ numberOp.domain := by
      rw [← hdom]
      obtain ⟨y, hy1, _⟩ := (LinearPMap.mem_graph_iff (S + T)).mp hmem_graph
      dsimp at hy1
      exact hy1 ▸ y.property
    exact harmonicVec_not_mem_numberOp_domain hmem_dom
  have hnotSA : ¬ IsSelfAdjoint (S + T) := fun hSA => hnotClosed hSA.isClosed
  have hnoStone : ¬ ∃ (U : TauCeti.Semigroups.StronglyContinuousGroup L2Nat) (hU : U.IsUnitary),
      U.complexGenerator hU = (-Complex.I) • (S + T) := by
    rintro ⟨U, hU, hgen⟩
    have hSA : IsSelfAdjoint (physicsGenerator U hU) :=
      stone_infinitesimal_generator_isSelfAdjoint U hU
    have heq : physicsGenerator U hU = S + T := by
      calc physicsGenerator U hU = Complex.I • U.complexGenerator hU := physicsGenerator_def U hU
        _ = Complex.I • ((-Complex.I) • (S + T)) := by rw [hgen]
        _ = S + T := by rw [smul_smul]; simp [Complex.I_mul_I]
    exact hnotSA (heq ▸ hSA)
  exact ⟨S, T, hS, hT, hdense, hnotClosed, hnotSA, hnoStone⟩

/-- Householder reflection across `v^⊥` on a complex Hilbert space:
`R_v(x) = x - (2 / ‖v‖²) ⟨v, x⟩ v`. -/
def householder {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : v ≠ 0) : H ≃ₗᵢ[ℂ] H :=
  let c : ℂ := ((2 / ‖v‖ ^ 2 : ℝ) : ℂ)
  let f : H →ₗ[ℂ] H :=
    LinearMap.id - (LinearMap.smulRight (innerSL ℂ v).toLinearMap (c • v))
  have hf_apply : ∀ x : H, f x = x - (⟪v, x⟫_ℂ * c) • v := by
    intro x
    simp [f, smul_smul]
  have hinner_v : ∀ x : H, ⟪v, f x⟫_ℂ = -⟪v, x⟫_ℂ := by
    intro x
    rw [hf_apply, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
    dsimp [c]
    push_cast
    field_simp [hvn]
    ring
  have hinv : ∀ x : H, f (f x) = x := by
    intro x
    rw [hf_apply (f x), hinner_v x, hf_apply x]
    simp only [neg_mul, neg_smul, sub_neg_eq_add, sub_add_cancel]
  have hnorm : ∀ x : H, ‖f x‖ = ‖x‖ := by
    intro x
    have hinner_eq : ⟪f x, f x⟫_ℂ = ⟪x, x⟫_ℂ := by
      rw [hf_apply, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left,
        inner_smul_right, inner_smul_left, inner_smul_right]
      simp only [inner_self_eq_norm_sq_to_K]
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      have hc_conj : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
      have hinner_sym : ⟪x, v⟫_ℂ = (starRingEnd ℂ) ⟪v, x⟫_ℂ := by
        rw [inner_conj_symm]
      rw [map_mul, hc_conj, hinner_sym]
      dsimp [c]
      push_cast
      field_simp [hvn]
      ring
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner_eq
    have hsqR : ‖f x‖ ^ 2 = ‖x‖ ^ 2 := by
      have hre := congrArg Complex.re hinner_eq
      simpa [sq] using hre
    nlinarith [norm_nonneg (f x), norm_nonneg x]
  { toLinearEquiv := LinearEquiv.ofLinearMap f f (by ext x; exact hinv x) (by ext x; exact hinv x)
    norm_map' := hnorm }

/-- Evaluation formula for the Householder reflection `householder v hv`. -/
theorem householder_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : v ≠ 0) (x : H) :
    householder v hv x = x - (⟪v, x⟫_ℂ * ((2 / ‖v‖ ^ 2 : ℝ) : ℂ)) • v := by
  change x - ⟪v, x⟫_ℂ • (((2 / ‖v‖ ^ 2 : ℝ) : ℂ) • v) = _
  rw [smul_smul]

/-- The Householder reflection is an involution (`(householder v hv).symm = householder v hv`). -/
theorem householder_symm_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : H) (hv : v ≠ 0) (x : H) :
    (householder v hv).symm x = householder v hv x := by
  rw [householder]
  rfl

/-- **Errata Counterexample 2** (`main.tex:178, 198`): on $\ell^2(\mathbb{N}, \mathbb{C})$,
taking $S$ to be the number operator and $T = R_v S R_v$ for the Householder reflection $R_v$
across $v^\perp$ with $v_n = (n + 1)^{-1} \notin D(S)$, both $S$ and $T$ are self-adjoint,
yet $D(S + T) = D(S) \cap D(T) \subseteq \{v\}^\perp$ is not even dense, so $S + T$ is neither
self-adjoint nor essentially self-adjoint. -/
theorem exists_selfAdjoint_add_not_dense_not_isEssentiallySelfAdjoint :
    ∃ S T : L2Nat →ₗ.[ℂ] L2Nat,
      IsSelfAdjoint S ∧ IsSelfAdjoint T ∧
      ¬ Dense ((S + T).domain : Set L2Nat) ∧
      ¬ IsSelfAdjoint (S + T) ∧
      ¬ (S + T).IsEssentiallySelfAdjoint := by
  let R : L2Nat ≃ₗᵢ[ℂ] L2Nat := householder harmonicVec harmonicVec_ne_zero
  let S : L2Nat →ₗ.[ℂ] L2Nat := numberOp
  let T : L2Nat →ₗ.[ℂ] L2Nat := LinearPMap.unitaryConj R numberOp
  have hS : IsSelfAdjoint S := numberOp_isSelfAdjoint
  have hT : IsSelfAdjoint T := (LinearPMap.isSelfAdjoint_unitaryConj_iff R numberOp).mpr hS
  have horth : ∀ x ∈ (S + T).domain, ⟪harmonicVec, x⟫_ℂ = 0 := by
    intro x hx
    have hxS : x ∈ numberOp.domain := hx.1
    have hxT : R.symm x ∈ numberOp.domain :=
      (LinearPMap.mem_unitaryConj_domain_iff (U := R) (A := numberOp)).mp hx.2
    have hRx : R x ∈ numberOp.domain := by
      simpa [R, householder_symm_apply] using hxT
    have hdiff : x - R x ∈ numberOp.domain := Submodule.sub_mem _ hxS hRx
    have hdiff_eq : x - R x =
        (⟪harmonicVec, x⟫_ℂ * ((2 / ‖harmonicVec‖ ^ 2 : ℝ) : ℂ)) • harmonicVec := by
      dsimp [R]
      rw [householder_apply]
      abel
    rw [hdiff_eq] at hdiff
    by_contra hne
    have hc_ne : ((2 / ‖harmonicVec‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
      apply Complex.ofReal_ne_zero.mpr
      have hnorm_pos : 0 < ‖harmonicVec‖ := norm_pos_iff.mpr harmonicVec_ne_zero
      positivity
    have hprod_ne : ⟪harmonicVec, x⟫_ℂ * ((2 / ‖harmonicVec‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hne hc_ne
    have hv_mem : harmonicVec ∈ numberOp.domain := by
      have hscaled := Submodule.smul_mem numberOp.domain
        (⟪harmonicVec, x⟫_ℂ * ((2 / ‖harmonicVec‖ ^ 2 : ℝ) : ℂ))⁻¹ hdiff
      rwa [smul_smul, inv_mul_cancel₀ hprod_ne, one_smul] at hscaled
    exact harmonicVec_not_mem_numberOp_domain hv_mem
  have hnotDense : ¬ Dense ((S + T).domain : Set L2Nat) := by
    intro hdense
    let K : Set L2Nat := {x : L2Nat | ⟪harmonicVec, x⟫_ℂ = 0}
    have hKclosed : IsClosed K := isClosed_eq (innerSL ℂ harmonicVec).continuous continuous_const
    have hsub : ((S + T).domain : Set L2Nat) ⊆ K := fun x hx => horth x hx
    have hvK : harmonicVec ∈ K := hKclosed.closure_subset (closure_mono hsub (hdense harmonicVec))
    have hvv : ⟪harmonicVec, harmonicVec⟫_ℂ = 0 := hvK
    exact harmonicVec_ne_zero (inner_self_eq_zero.mp hvv)
  have hnotSA : ¬ IsSelfAdjoint (S + T) := fun hSA => hnotDense hSA.dense_domain
  have hnotESA : ¬ (S + T).IsEssentiallySelfAdjoint :=
    fun hESA => hnotDense hESA.dense_domain
  exact ⟨S, T, hS, hT, hnotDense, hnotSA, hnotESA⟩

/-- Bounded self-adjoint rank-2 swap operator on $\ell^2(\mathbb{N}, \mathbb{C})$ swapping
coordinates `0` and `1` and annihilating coordinates `n ≥ 2`. -/
def swap01Op : L2Nat →L[ℂ] L2Nat :=
  let e0 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 0 1
  let e1 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 1 1
  (innerSL ℂ e1).smulRight e0 + (innerSL ℂ e0).smulRight e1

/-- Evaluation of `swap01Op` on coordinates. -/
private theorem swap01Op_isSelfAdjoint : IsSelfAdjoint swap01Op := by
  let e0 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 0 1
  let e1 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 1 1
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪⟪e1, x⟫_ℂ • e0 + ⟪e0, x⟫_ℂ • e1, y⟫_ℂ =
    ⟪x, ⟪e1, y⟫_ℂ • e0 + ⟪e0, y⟫_ℂ • e1⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right]
  have h1 : (starRingEnd ℂ) ⟪e1, x⟫_ℂ = ⟪x, e1⟫_ℂ := inner_conj_symm _ _
  have h0 : (starRingEnd ℂ) ⟪e0, x⟫_ℂ = ⟪x, e0⟫_ℂ := inner_conj_symm _ _
  rw [h1, h0]
  ring

private theorem inner_lp_single_one (i : ℕ) (x : L2Nat) :
    ⟪lp.single (E := fun _ : ℕ => ℂ) 2 i 1, x⟫_ℂ = x i := by
  rw [lp.inner_eq_tsum]
  rw [tsum_eq_single i]
  · simp [lp.single_apply]
  · intro j hji
    simp [lp.single_apply, hji]

/-- **Intended-domain non-vacuity witness** for the repaired Trotter Product Formula: there exist
genuinely unbounded, noncommuting self-adjoint operators `S, T` on $\ell^2(\mathbb{N}, \mathbb{C})$
such that `S + T` is self-adjoint on `D(S) ∩ D(T)` (and thus `trotter_product_formula_strong`
applies nontrivially). -/
theorem exists_unbounded_noncommuting_trotter_witness :
    ∃ (S T : L2Nat →ₗ.[ℂ] L2Nat) (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
      (hST : IsSelfAdjoint (S + T)),
      (∀ C : ℝ, ∃ x : S.domain, C * ‖(x : L2Nat)‖ < ‖S x‖) ∧
      (∃ x : L2Nat, ∃ hxS : x ∈ S.domain, ∃ hxT : x ∈ T.domain,
        ∃ hTxS : T ⟨x, hxT⟩ ∈ S.domain, ∃ hSxT : S ⟨x, hxS⟩ ∈ T.domain,
          S ⟨T ⟨x, hxT⟩, hTxS⟩ ≠ T ⟨S ⟨x, hxS⟩, hSxT⟩) ∧
      (∀ (t : ℝ) (ξ : L2Nat),
        Tendsto (fun n : ℕ =>
            (((expNegI S hS (t / n)).comp (expNegI T hT (t / n))) ^ n) ξ)
          atTop (𝓝 (expNegI (S + T) hST t ξ))) := by
  let S : L2Nat →ₗ.[ℂ] L2Nat := numberOp
  let T : L2Nat →ₗ.[ℂ] L2Nat := numberOp + swap01Op.toLinearMap.toPMap ⊤
  have hS : IsSelfAdjoint S := numberOp_isSelfAdjoint
  have hT_esa : T.IsEssentiallySelfAdjoint :=
    hS.isEssentiallySelfAdjoint.add_bounded swap01Op_isSelfAdjoint
  have hT_closed : T.IsClosed :=
    (LinearPMap.isClosed_add_toPMap_top_iff numberOp swap01Op).mpr hS.isClosed
  have hT : IsSelfAdjoint T := by
    have hcl : T.closure = T := hT_closed.closure_eq
    simpa [hcl] using hT_esa.isSelfAdjoint_closure
  have hST_eq : S + T = lpDiagonalOp (fun n : ℕ => ((2 * n : ℝ) : ℂ)) +
      swap01Op.toLinearMap.toPMap ⊤ := by
    refine LinearPMap.ext ?_ ?_
    · ext x
      simp only [LinearPMap.add_domain, Submodule.mem_inf, S, T, numberOp, lpDiagonalOp_domain,
        mem_lpDiagonalOpDomain_iff_summable, LinearMap.toPMap_domain, Submodule.mem_top, and_true]
      constructor
      · intro hx
        have h2 : Summable (fun n : ℕ => 4 * (‖(n : ℂ)‖ ^ 2 * ‖x n‖ ^ 2)) := hx.1.mul_left 4
        refine h2.congr fun n => ?_
        have hnorm : ‖((2 * n : ℝ) : ℂ)‖ = 2 * ‖(n : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
        rw [hnorm]
        ring
      · intro hx
        have h4 : Summable (fun n : ℕ => (4 : ℝ)⁻¹ * (‖((2 * n : ℝ) : ℂ)‖ ^ 2 * ‖x n‖ ^ 2)) :=
          hx.mul_left 4⁻¹
        have hx1 : Summable (fun n : ℕ => ‖(n : ℂ)‖ ^ 2 * ‖x n‖ ^ 2) := by
          refine h4.congr fun n => ?_
          have hnorm : ‖((2 * n : ℝ) : ℂ)‖ = 2 * ‖(n : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_natCast]
          rw [hnorm]
          ring
        exact ⟨hx1, hx1⟩
    · intro x hx1 hx2
      ext n
      change (S ⟨x, hx1.1⟩ + (S ⟨x, hx1.2.1⟩ + swap01Op x)) n =
        (lpDiagonalOp (fun k : ℕ => ((2 * k : ℝ) : ℂ)) ⟨x, hx2.1⟩ + swap01Op x) n
      simp only [lp.coeFn_add, Pi.add_apply, S, numberOp, lpDiagonalOp_apply]
      push_cast
      ring
  have h2S : IsSelfAdjoint (lpDiagonalOp (fun n : ℕ => ((2 * n : ℝ) : ℂ))) :=
    isSelfAdjoint_lpDiagonalOp_ofReal (fun n : ℕ => (2 * n : ℝ))
  have hST_esa : (S + T).IsEssentiallySelfAdjoint := by
    rw [hST_eq]
    exact h2S.isEssentiallySelfAdjoint.add_bounded swap01Op_isSelfAdjoint
  have hST_closed : (S + T).IsClosed := by
    rw [hST_eq]
    exact (LinearPMap.isClosed_add_toPMap_top_iff _ swap01Op).mpr h2S.isClosed
  have hST : IsSelfAdjoint (S + T) := by
    have hcl : (S + T).closure = S + T := hST_closed.closure_eq
    simpa [hcl] using hST_esa.isSelfAdjoint_closure
  refine ⟨S, T, hS, hT, hST, ?_, ?_, fun t ξ => trotter_product_formula_strong S T hS hT hST t ξ⟩
  · intro C
    obtain ⟨N, hN⟩ := exists_nat_gt C
    let eN : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 N 1
    have heN_dom : eN ∈ S.domain := lpDiagonalOp_single_mem _ N 1
    refine ⟨⟨eN, heN_dom⟩, ?_⟩
    have hnorm_eN : ‖eN‖ = 1 := by
      simp [eN, lp.norm_single]
    have hSeN : S ⟨eN, heN_dom⟩ = (N : ℂ) • eN := by
      have h1 := lpDiagonalOp_single (fun n : ℕ => (n : ℂ)) N (1 : ℂ)
      ext k
      have hk := congrFun (congrArg (fun v : L2Nat => (v : ℕ → ℂ)) h1) k
      simpa [S, numberOp, eN, lp.single_apply] using hk
    rw [hSeN, norm_smul, Complex.norm_natCast, hnorm_eN, mul_one, mul_one]
    exact hN
  · let e0 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 0 1
    let e1 : L2Nat := lp.single (E := fun _ : ℕ => ℂ) 2 1 1
    have he0S : e0 ∈ S.domain := lpDiagonalOp_single_mem _ 0 1
    have he1S : e1 ∈ S.domain := lpDiagonalOp_single_mem _ 1 1
    have he0T : e0 ∈ T.domain := ⟨he0S, trivial⟩
    have hSe0 : S ⟨e0, he0S⟩ = 0 := by
      ext k
      change (k : ℂ) * e0 k = 0
      by_cases hk : k = 0
      · subst hk; simp
      · simp [e0, lp.single_apply, hk]
    have hBe0 : swap01Op e0 = e1 := by
      change ⟪e1, e0⟫_ℂ • e0 + ⟪e0, e0⟫_ℂ • e1 = e1
      rw [inner_lp_single_one 1 e0, inner_lp_single_one 0 e0]
      simp [e0, lp.single_apply]
    have hTe0 : T ⟨e0, he0T⟩ = e1 := by
      change S ⟨e0, he0S⟩ + swap01Op e0 = e1
      rw [hSe0, hBe0, zero_add]
    have hTxS : T ⟨e0, he0T⟩ ∈ S.domain := by
      rw [hTe0]
      exact he1S
    have hSxT : S ⟨e0, he0S⟩ ∈ T.domain := by
      rw [hSe0]
      exact Submodule.zero_mem _
    refine ⟨e0, he0S, he0T, hTxS, hSxT, ?_⟩
    intro heq
    have h1 := congrFun (congrArg (fun v : L2Nat => (v : ℕ → ℂ)) heq) 1
    have hLHS : S ⟨T ⟨e0, he0T⟩, hTxS⟩ 1 = 1 := by
      have hsub : (⟨T ⟨e0, he0T⟩, hTxS⟩ : S.domain) = ⟨e1, he1S⟩ := Subtype.ext hTe0
      rw [hsub]
      dsimp only [S, numberOp]
      rw [lpDiagonalOp_apply]
      simp [e1, lp.single_apply]
    have hRHS : T ⟨S ⟨e0, he0S⟩, hSxT⟩ 1 = 0 := by
      have hT0 : T ⟨S ⟨e0, he0S⟩, hSxT⟩ = 0 := by
        have hsub : (⟨S ⟨e0, he0S⟩, hSxT⟩ : T.domain) = 0 := Subtype.ext hSe0
        rw [hsub]
        exact T.toFun.map_zero
      rw [hT0]
      rfl
    rw [hLHS, hRHS] at h1
    norm_num at h1

end

end Papers.arxiv_2310_13296
