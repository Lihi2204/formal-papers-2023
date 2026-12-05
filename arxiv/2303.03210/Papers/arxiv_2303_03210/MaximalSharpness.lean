module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.MinimalSharpness

import Papers.arxiv_2303_03210.DualSeminorms

/-!
# Sharpness of the $(2^n - 1)$ Inverted Triangle Inequality for Maximal Bases

This module formalizes the asymptotic sharpness of the constant $2^n - 1$ in the inverted triangle
inequality for $f$-maximal orthonormal bases from Section 4
(`\section{Lower Bounds}`) of Stefan Gerdjikov and Nikolai Nikolov, *Some inequalities for norms in
$\mathbb{R}^n$ and $\mathbb{C}^n$* (`arXiv:2303.03210v1`), under standard Lean axioms.

Given $n \ge 1$, any `Fin n`-indexed orthonormal basis `e` of an inner product space `V` over an
`RCLike` scalar field `𝕜`, and $\varepsilon > 0$, we construct a finite spherical family of scaled
unit vectors $u_k = c^{k-1} u'_k$ ($c \in (0, 1)$, $\alpha \in (0, \pi)$) whose
supremum-of-inner-products norm `f` admits `e` as its unique (up to `AreEquivalent`) $f$-maximal
orthonormal basis while violating the $(2^n - 1 - \varepsilon)$ inverted triangle inequality at the
geometric tangent witness $w_i = \tan^{i-1}(\alpha / 2)$. Specializing to `EuclideanSpace ℂ (Fin n)`
and pulling back along `ofRealLinearIsometry n` yields simultaneous sharpness on $\mathbb{C}^n$ and
$\mathbb{R}^n$.

## Main declarations

In `Papers.arxiv_2303_03210`:

* `exists_isMaximalBasis_unique_lt`: sharpness of $2^n - 1$ for $f$-maximal orthonormal bases over
  any `RCLike` scalar field `𝕜`.
* `exists_isMaximalBasis_complex_lt`: simultaneous sharpness of $2^n - 1$ for $f$-maximal
  orthonormal bases on `EuclideanSpace ℂ (Fin n)` and `EuclideanSpace ℝ (Fin n)`.

## Source correspondence

* `main.tex` (`\section{Lower Bounds}`, lines 503–555): `exists_isMaximalBasis_unique_lt`,
  `exists_isMaximalBasis_complex_lt`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2303_03210

/-! ### 1. Private coordinate and real-restriction helpers -/

section LocalHelpers
variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private noncomputable def coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u : Fin k → ℝ) :
    V := ∑ i : Fin k, (u i : 𝕜) • e i
private lemma inner_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u w : Fin k → ℝ) :
    ⟪coordToVec e u, coordToVec e w⟫_𝕜 = ((∑ i : Fin k, u i * w i : ℝ) : 𝕜) := by
  simp only [coordToVec, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_ofReal, orthonormal_iff_ite.mp e.orthonormal, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  push_cast; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
private lemma norm_inner_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u w : Fin k → ℝ) :
    ‖⟪coordToVec e u, coordToVec e w⟫_𝕜‖ = |∑ i : Fin k, u i * w i| := by
  rw [inner_coordToVec, RCLike.norm_ofReal]
private lemma norm_sq_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u : Fin k → ℝ) :
    ‖coordToVec e u‖ ^ 2 = ∑ i : Fin k, u i ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (coordToVec e u)
  rw [inner_coordToVec, ← RCLike.ofReal_pow] at h
  simpa only [sq] using (RCLike.ofReal_injective h).symm
private lemma inner_basis_coordToVec {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (u : Fin k → ℝ)
    (i : Fin k) : ⟪e i, coordToVec e u⟫_𝕜 = (u i : 𝕜) := by
  simp [coordToVec, inner_sum, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal]
private lemma norm_inner_coordToVec_basis {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (u : Fin k → ℝ) (i : Fin k) : ‖⟪coordToVec e u, e i⟫_𝕜‖ = |u i| := by
  rw [← inner_conj_symm, inner_basis_coordToVec, RCLike.conj_ofReal, RCLike.norm_ofReal]
private lemma coordToVec_cons {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) (a : ℝ)
    (u : Fin m → ℝ) : coordToVec e (Fin.cons a u) =
      (a : 𝕜) • e 0 + (𝕜 ∙ e 0)ᗮ.subtype (coordToVec (tailOrthogonal e) u) := by
  rw [coordToVec, Fin.sum_univ_succ, Fin.cons_zero]; congr 1
  simp only [coordToVec, Fin.cons_succ, map_sum, map_smul, Submodule.coe_subtype,
    coe_tailOrthogonal_apply e]
private lemma coordToVec_scale {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) (c : ℝ) (u : Fin k → ℝ) :
    coordToVec e (fun j ↦ c * u j) = (c : 𝕜) • coordToVec e u := by
  simp only [coordToVec, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; push_cast; rfl
private lemma coordToVec_ne_zero {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V) {u : Fin k → ℝ}
    {i : Fin k} (hi : u i ≠ 0) : coordToVec e u ≠ 0 := fun h0 ↦
  RCLike.ofReal_ne_zero.mpr hi (by rw [← inner_basis_coordToVec e u i, h0, inner_zero_right])

private noncomputable def coordFinset {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (L : List (Fin k → ℝ)) : Finset V := by classical exact (L.map (coordToVec e)).toFinset
private lemma mem_coordFinset_iff {k : ℕ} {e : OrthonormalBasis (Fin k) 𝕜 V}
    {L : List (Fin k → ℝ)} {x : V} : x ∈ coordFinset e L ↔ ∃ u ∈ L, coordToVec e u = x := by
  classical simp [coordFinset]
private noncomputable def coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    (L : List (Fin k → ℝ)) : Seminorm 𝕜 V := finsetSupInner 𝕜 (coordFinset e L)
private lemma norm_inner_le_coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {u : Fin k → ℝ} (hu : u ∈ L) (v : V) :
    ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ coordSeminorm e L v :=
  norm_inner_le_finsetSupInner (𝕜 := 𝕜) (mem_coordFinset_iff.mpr ⟨u, hu, rfl⟩) v
private lemma coordSeminorm_le_iff {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {v : V} {r : ℝ} (hr : 0 ≤ r) :
    coordSeminorm e L v ≤ r ↔ ∀ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ r := by
  rw [coordSeminorm, finsetSupInner_le_iff hr]
  exact ⟨fun h u hu ↦ h _ (mem_coordFinset_iff.mpr ⟨u, hu, rfl⟩),
    fun h _ hx ↦ by rcases mem_coordFinset_iff.mp hx with ⟨u, hu, rfl⟩; exact h u hu⟩
private lemma exists_mem_eq_coordSeminorm {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} (hL : L ≠ []) (v : V) :
    ∃ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ = coordSeminorm e L v := by
  obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil _ hL
  obtain ⟨_, hy, hy_eq⟩ := exists_mem_eq_finsetSupInner (𝕜 := 𝕜)
    ⟨coordToVec e u₀, mem_coordFinset_iff.mpr ⟨u₀, hu₀, rfl⟩⟩ v
  rcases mem_coordFinset_iff.mp hy with ⟨u, hu, rfl⟩; exact ⟨u, hu, hy_eq⟩
private lemma coordSeminorm_eq_of_le_of_exists {k : ℕ} (e : OrthonormalBasis (Fin k) 𝕜 V)
    {L : List (Fin k → ℝ)} {v : V} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ u ∈ L, ‖⟪v, coordToVec e u⟫_𝕜‖ ≤ M)
    (hex : ∃ u ∈ L, M ≤ ‖⟪v, coordToVec e u⟫_𝕜‖) : coordSeminorm e L v = M := by
  refine le_antisymm ((coordSeminorm_le_iff e hM).mpr hle) ?_
  rcases hex with ⟨u, hu, hMu⟩; exact hMu.trans (norm_inner_le_coordSeminorm e hu v)
private lemma inner_orth_cons_scale {m : ℕ} (e : OrthonormalBasis (Fin (m + 2)) 𝕜 V)
    (v' : (𝕜 ∙ e 0)ᗮ) (a σ : ℝ) (u : Fin (m + 1) → ℝ) :
    ‖⟪(v' : V), coordToVec e (Fin.cons a (fun j ↦ σ * u j))⟫_𝕜‖ =
      |σ| * ‖⟪v', coordToVec (tailOrthogonal e) u⟫_𝕜‖ := by
  have hv0 : ⟪(v' : V), e 0⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.2, map_zero]
  rw [coordToVec_cons, coordToVec_scale, inner_add_right, inner_smul_right, hv0, mul_zero,
    zero_add, map_smul, Submodule.coe_subtype, inner_smul_right, norm_mul, RCLike.norm_ofReal]; rfl
private lemma fin_one_repr_norm (e : OrthonormalBasis (Fin 1) 𝕜 V) (v : V) :
    v = ⟪e 0, v⟫_𝕜 • e 0 ∧ ‖v‖ = ‖⟪e 0, v⟫_𝕜‖ := by
  have hrepr : v = ⟪e 0, v⟫_𝕜 • e 0 := by
    conv_lhs => rw [← e.sum_repr' v]
    exact Fin.sum_univ_one fun i ↦ ⟪e i, v⟫_𝕜 • e i
  refine ⟨hrepr, ?_⟩; conv_lhs => rw [hrepr]; rw [norm_smul, e.orthonormal.1 0, mul_one]
private lemma decomp_orth_zero {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) (v : V) :
    ∃ v' : (𝕜 ∙ e 0)ᗮ,
      v = ⟪e 0, v⟫_𝕜 • e 0 + (v' : V) ∧ ‖v‖ ^ 2 = ‖⟪e 0, v⟫_𝕜‖ ^ 2 + ‖v'‖ ^ 2 := by
  have hmem : v - ⟪e 0, v⟫_𝕜 • e 0 ∈ (𝕜 ∙ e 0)ᗮ := by
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right]
  let v' : (𝕜 ∙ e 0)ᗮ := ⟨v - ⟪e 0, v⟫_𝕜 • e 0, hmem⟩
  have hv_eq : v = ⟪e 0, v⟫_𝕜 • e 0 + (v' : V) := by simp [v']
  have horth : ⟪⟪e 0, v⟫_𝕜 • e 0, (v' : V)⟫_𝕜 = 0 := by
    rw [inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.2, mul_zero]
  have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (⟪e 0, v⟫_𝕜 • e 0) (v' : V) horth
  rw [← hv_eq, norm_smul, e.orthonormal.1 0, mul_one, Submodule.norm_coe, ← sq, ← sq, ← sq] at hp
  exact ⟨v', hv_eq, hp⟩
private lemma tail_collinear_succ {m : ℕ} {e : OrthonormalBasis (Fin (m + 2)) 𝕜 V}
    {j : Fin (m + 1)} {u : V} (hu : ‖u‖ = 1) (horth : ∀ k < j.succ, ⟪e k, u⟫_𝕜 = 0)
    (hstep : ∀ u' : (𝕜 ∙ e 0)ᗮ, (u' : V) = u → ‖u'‖ = 1 →
      (∀ k < j, ⟪tailOrthogonal e k, u'⟫_𝕜 = 0) →
        ∃ α : 𝕜, ‖α‖ = 1 ∧ u' = α • tailOrthogonal e j) :
    ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • e j.succ := by
  obtain ⟨α, hα, hu'_eq⟩ := hstep
    ⟨u, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (horth 0 (Fin.succ_pos j))⟩ rfl hu
    fun k hk ↦ by
      simpa only [Submodule.coe_inner, coe_tailOrthogonal_apply e] using
        horth k.succ (Fin.succ_lt_succ_iff.mpr hk)
  refine ⟨α, hα, ?_⟩
  simpa only [Submodule.coe_smul_of_tower, coe_tailOrthogonal_apply e] using
    congrArg (fun x : (𝕜 ∙ e 0)ᗮ ↦ (x : V)) hu'_eq

private noncomputable def realCoordVec {n : ℕ} (w : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  (WithLp.equiv 2 (Fin n → ℝ)).symm w
private lemma realCoordVec_ne_zero {n : ℕ} {w : Fin n → ℝ} {i : Fin n} (hi : w i ≠ 0) :
    realCoordVec w ≠ 0 := fun h0 ↦ hi (by change realCoordVec w i = 0; rw [h0]; rfl)
private lemma ofRealLinearIsometry_realCoordVec {n : ℕ} (w : Fin n → ℝ) :
    ofRealLinearIsometry n (realCoordVec w) =
      coordToVec (EuclideanSpace.basisFun (Fin n) ℂ) w := by
  ext j; simp only [ofRealLinearIsometry_apply, realCoordVec, coordToVec]
  change (w j : ℂ) = (∑ i : Fin n, (w i : ℂ) • EuclideanSpace.basisFun (Fin n) ℂ i) j
  simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
private lemma restrictReal_eq_zero_imp {n : ℕ} {f : Seminorm ℂ (EuclideanSpace ℂ (Fin n))}
    (hf : ∀ w, f w = 0 → w = 0) :
    ∀ w : EuclideanSpace ℝ (Fin n),
      ((f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap) w = 0 → w = 0 := by
  intro x hx
  have h0 : ofRealLinearIsometry n x = 0 := by simpa using hf _ hx
  exact (ofRealLinearIsometry n).injective (h0.trans (map_zero _).symm)
private lemma restrictReal_orth {n : ℕ} {i : Fin n} {u : EuclideanSpace ℝ (Fin n)}
    (horth : ∀ k < i, ⟪EuclideanSpace.basisFun (Fin n) ℝ k, u⟫_ℝ = 0) :
    ∀ k < i, ⟪EuclideanSpace.basisFun (Fin n) ℂ k, ofRealLinearIsometry n u⟫_ℂ = 0 := fun k hk ↦ by
  rw [← ofRealLinearIsometry_basisFun, inner_ofRealLinearIsometry, horth k hk, Complex.ofReal_zero]
private lemma restrictReal_collinear {n : ℕ} {i : Fin n} {u : EuclideanSpace ℝ (Fin n)} {α : ℂ}
    (hα : ‖α‖ = 1) (hu : ofRealLinearIsometry n u = α • EuclideanSpace.basisFun (Fin n) ℂ i) :
    ∃ r : ℝ, ‖r‖ = 1 ∧ u = r • EuclideanSpace.basisFun (Fin n) ℝ i := by
  have hcoord : (u i : ℂ) = α := by
    simpa [EuclideanSpace.basisFun_apply] using congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z i) hu
  refine ⟨u i, by rw [← Complex.norm_real, hcoord, hα], ?_⟩
  ext j; have hj := congrArg (fun z : EuclideanSpace ℂ (Fin n) ↦ z j) hu
  rw [ofRealLinearIsometry_apply, ← hcoord] at hj
  rcases eq_or_ne j i with rfl | hji
  · simp [EuclideanSpace.basisFun_apply]
  · simpa [EuclideanSpace.basisFun_apply, hji] using hj
private lemma restrictReal_sum_eq {n : ℕ} (f : Seminorm ℂ (EuclideanSpace ℂ (Fin n)))
    (v : EuclideanSpace ℝ (Fin n)) :
    (∑ i : Fin n, ‖⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ‖ *
        ((f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap)
          (EuclideanSpace.basisFun (Fin n) ℝ i)) =
      ∑ i : Fin n, ‖⟪ofRealLinearIsometry n v,
        EuclideanSpace.basisFun (Fin n) ℂ i⟫_ℂ‖ * f (EuclideanSpace.basisFun (Fin n) ℂ i) :=
  Finset.sum_congr rfl fun i _ ↦ by
    rw [← ofRealLinearIsometry_basisFun, inner_ofRealLinearIsometry, Complex.norm_real]; rfl
end LocalHelpers

/-! ### 2. Asymptotic sharpness for $f$-maximal bases -/

section MaximalLowerBounds

private noncomputable def maxUnitVec (α : ℝ) : (m : ℕ) → Fin (m + 1) → Fin (m + 1) → ℝ
  | 0, _ => fun _ ↦ 1
  | m + 1, k => Fin.cases (Fin.cons 1 0)
      (fun j ↦ Fin.cons (Real.cos α) (fun i ↦ Real.sin α * maxUnitVec α m j i)) k
private noncomputable def maxVec (c α : ℝ) (m : ℕ) (k : Fin (m + 1)) : Fin (m + 1) → ℝ :=
  fun i ↦ c ^ (k : ℕ) * maxUnitVec α m k i
private noncomputable def maxVecs (c α : ℝ) (m : ℕ) : List (Fin (m + 1) → ℝ) :=
  (List.finRange (m + 1)).map (maxVec c α m)
private noncomputable def maxWitness (α : ℝ) (m : ℕ) (i : Fin (m + 1)) : ℝ :=
  Real.tan (α / 2) ^ (i : ℕ)
private lemma sum_sq_maxUnitVec (α : ℝ) :
    ∀ (m : ℕ) (k : Fin (m + 1)), ∑ i : Fin (m + 1), maxUnitVec α m k i ^ 2 = 1
  | 0, _ => by simp [maxUnitVec]
  | m + 1, k => Fin.cases (by simp [maxUnitVec, Fin.sum_univ_succ (n := m + 1)]) (fun j ↦ by
      rw [Fin.sum_univ_succ (n := m + 1)]
      simp only [maxUnitVec, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, mul_pow,
        ← Finset.mul_sum, sum_sq_maxUnitVec α m j, mul_one, Real.cos_sq_add_sin_sq]) k
private lemma trig_half_angle_identities {α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi) :
    0 < Real.sin α ∧ 0 < Real.tan (α / 2) ∧ Real.cos α + Real.sin α * Real.tan (α / 2) = 1 ∧
      Real.tan (α / 2) * Real.sin α = 2 * Real.sin (α / 2) ^ 2 := by
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 hα1
  have hsin2 : 0 < Real.sin (α / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos2 : 0 < Real.cos (α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hcos2_ne : Real.cos (α / 2) ≠ 0 := hcos2.ne'
  have h2α : α = 2 * (α / 2) := by ring
  have hsin_double : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
    conv_lhs => rw [h2α]; exact Real.sin_two_mul (α / 2)
  have hcos_double : Real.cos α = Real.cos (α / 2) ^ 2 - Real.sin (α / 2) ^ 2 := by
    conv_lhs => rw [h2α]; exact Real.cos_two_mul' (α / 2)
  have hprod : Real.tan (α / 2) * Real.sin α = 2 * Real.sin (α / 2) ^ 2 := by
    rw [Real.tan_eq_sin_div_cos, hsin_double]; field_simp
  exact ⟨hsin, by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsin2 hcos2,
    by rw [mul_comm (Real.sin α), hprod, hcos_double]; linarith [Real.cos_sq_add_sin_sq (α / 2)],
    hprod⟩
private lemma dot_maxWitness_maxUnitVec {α : ℝ} (hα0 : 0 < α) (hα1 : α < Real.pi) :
    ∀ (m : ℕ) (k : Fin (m + 1)), ∑ i : Fin (m + 1), maxWitness α m i * maxUnitVec α m k i = 1
  | 0, _ => by simp [maxWitness, maxUnitVec]
  | m + 1, k => Fin.cases (by simp [maxWitness, maxUnitVec, Fin.sum_univ_succ (n := m + 1)])
      (fun j ↦ by
        obtain ⟨_, _, hsum, _⟩ := trig_half_angle_identities hα0 hα1
        rw [Fin.sum_univ_succ (n := m + 1), show maxWitness α (m + 1) 0 = 1 by simp [maxWitness]]
        have hs : ∀ i : Fin (m + 1), maxWitness α (m + 1) i.succ =
            Real.tan (α / 2) * maxWitness α m i := fun _ ↦ by simp [maxWitness, pow_succ']
        simp only [maxUnitVec, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, one_mul, hs]
        have hpull : (∑ i : Fin (m + 1),
            Real.tan (α / 2) * maxWitness α m i * (Real.sin α * maxUnitVec α m j i)) =
            Real.sin α * Real.tan (α / 2) *
              ∑ i : Fin (m + 1), maxWitness α m i * maxUnitVec α m j i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hpull, dot_maxWitness_maxUnitVec hα0 hα1 m j, mul_one]; exact hsum) k

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

private noncomputable def maxSeminorm (c α : ℝ) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) : Seminorm 𝕜 V := coordSeminorm e (maxVecs c α m)
private lemma mem_maxVecs_iff {c α : ℝ} {m : ℕ} {u : Fin (m + 1) → ℝ} :
    u ∈ maxVecs c α m ↔ ∃ k : Fin (m + 1), maxVec c α m k = u := by simp [maxVecs]
private lemma maxVecs_nonempty (c α : ℝ) (m : ℕ) : maxVecs c α m ≠ [] := by
  simp [maxVecs, List.finRange_succ]
private lemma coordToVec_maxVec_zero (c α : ℝ) :
    ∀ (m : ℕ) (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V), coordToVec e (maxVec c α m 0) = e 0
  | 0, e => by simp [coordToVec, maxVec, maxUnitVec]
  | m + 1, e => by simp [coordToVec, Fin.sum_univ_succ (n := m + 1), maxVec, maxUnitVec]
private lemma norm_coordToVec_maxVec {c : ℝ} (hc0 : 0 ≤ c) (α : ℝ) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) (k : Fin (m + 1)) :
    ‖coordToVec e (maxVec c α m k)‖ = c ^ (k : ℕ) := by
  have hu : ‖coordToVec e (maxUnitVec α m k)‖ = 1 := by
    have hsq := norm_sq_coordToVec e (maxUnitVec α m k)
    rw [sum_sq_maxUnitVec] at hsq; nlinarith [norm_nonneg (coordToVec e (maxUnitVec α m k))]
  change ‖coordToVec e (fun i ↦ c ^ (k : ℕ) * maxUnitVec α m k i)‖ = c ^ (k : ℕ)
  rw [coordToVec_scale, norm_smul, hu, mul_one, RCLike.norm_ofReal,
    abs_of_nonneg (pow_nonneg hc0 _)]

private lemma maxSeminorm_tail {c α : ℝ} (hc0 : 0 < c) (hα0 : 0 < α) (hα1 : α < Real.pi) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 2)) 𝕜 V) (v' : (𝕜 ∙ e 0)ᗮ) :
    maxSeminorm c α e (v' : V) = (c * Real.sin α) * maxSeminorm c α (tailOrthogonal e) v' := by
  obtain ⟨hsin, _, _, _⟩ := trig_half_angle_identities hα0 hα1
  have hcsin : 0 < c * Real.sin α := mul_pos hc0 hsin
  have hv0 : ⟪(v' : V), e 0⟫_𝕜 = 0 := by
    rw [← inner_conj_symm, Submodule.mem_orthogonal_singleton_iff_inner_right.mp v'.2, map_zero]
  have hsucc : ∀ j : Fin (m + 1),
      ‖⟪(v' : V), coordToVec e (maxVec c α (m + 1) j.succ)⟫_𝕜‖ =
        (c * Real.sin α) * ‖⟪v', coordToVec (tailOrthogonal e) (maxVec c α m j)⟫_𝕜‖ := fun j ↦ by
    have hvec : maxVec c α (m + 1) j.succ = Fin.cons (c ^ ((j : ℕ) + 1) * Real.cos α)
        (fun i ↦ (c * Real.sin α) * maxVec c α m j i) := by
      ext i; refine Fin.cases (by simp [maxVec, maxUnitVec]) (fun _ ↦ ?_) i
      simp only [maxVec, maxUnitVec, Fin.cases_succ, Fin.cons_succ, Fin.val_succ, pow_succ']; ring
    rw [hvec, inner_orth_cons_scale, abs_of_pos hcsin]
  refine coordSeminorm_eq_of_le_of_exists e (mul_nonneg hcsin.le (apply_nonneg _ _))
    (fun u hu ↦ ?_) ?_
  · rcases mem_maxVecs_iff.mp hu with ⟨k, rfl⟩
    refine Fin.cases ?_ (fun j ↦ ?_) k
    · rw [coordToVec_maxVec_zero, hv0, norm_zero]; exact mul_nonneg hcsin.le (apply_nonneg _ _)
    · rw [hsucc j]; exact mul_le_mul_of_nonneg_left
        (norm_inner_le_coordSeminorm (tailOrthogonal e) (mem_maxVecs_iff.mpr ⟨j, rfl⟩) v') hcsin.le
  · obtain ⟨u, hu, hu_eq⟩ :=
      exists_mem_eq_coordSeminorm (tailOrthogonal e) (maxVecs_nonempty c α m) v'
    rcases mem_maxVecs_iff.mp hu with ⟨j, rfl⟩
    exact ⟨maxVec c α (m + 1) j.succ, mem_maxVecs_iff.mpr ⟨j.succ, rfl⟩,
      by rw [hsucc j, hu_eq, maxSeminorm]⟩

private lemma maxSeminorm_sphere_zero {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) {m : ℕ}
    (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    maxSeminorm c α e (e 0) = 1 ∧ (∀ v : V, ‖v‖ = 1 → maxSeminorm c α e v ≤ 1) ∧
      (∀ v : V, ‖v‖ = 1 → 1 ≤ maxSeminorm c α e v → ∃ β : 𝕜, ‖β‖ = 1 ∧ v = β • e 0) := by
  have hle_one : ∀ v : V, ‖v‖ = 1 → maxSeminorm c α e v ≤ 1 := fun v hv ↦ by
    refine (coordSeminorm_le_iff e zero_le_one).mpr fun u hu ↦ ?_
    rcases mem_maxVecs_iff.mp hu with ⟨k, rfl⟩
    exact (norm_inner_le_norm _ _).trans
      (by rw [hv, one_mul, norm_coordToVec_maxVec hc0.le]; exact pow_le_one₀ hc0.le hc1.le)
  have he0 : maxSeminorm c α e (e 0) = 1 := le_antisymm (hle_one (e 0) (e.orthonormal.1 0)) (by
    have hle := norm_inner_le_coordSeminorm e (L := maxVecs c α m) (mem_maxVecs_iff.mpr ⟨0, rfl⟩)
      (e 0)
    rwa [coordToVec_maxVec_zero, e.inner_eq_one 0, norm_one] at hle)
  refine ⟨he0, hle_one, fun v hv hge ↦ ?_⟩
  obtain ⟨u, hu, hx_eq⟩ := exists_mem_eq_coordSeminorm e (maxVecs_nonempty c α m) v
  rcases mem_maxVecs_iff.mp hu with ⟨k, rfl⟩
  have hk0 : k = 0 := by
    by_contra hkne
    have hlt1 : ‖⟪v, coordToVec e (maxVec c α m k)⟫_𝕜‖ < 1 := (norm_inner_le_norm _ _).trans_lt (by
      rw [hv, one_mul, norm_coordToVec_maxVec hc0.le]
      exact pow_lt_one₀ hc0.le hc1 (Fin.val_ne_of_ne hkne))
    rw [hx_eq, ← maxSeminorm] at hlt1; linarith
  subst hk0; rw [coordToVec_maxVec_zero, norm_inner_symm] at hx_eq
  obtain ⟨v', hv_eq, hpyth⟩ := decomp_orth_zero e v
  have hβ_ge : 1 ≤ ‖⟪e 0, v⟫_𝕜‖ := by rw [hx_eq]; exact hge
  have hv'_zero : (v' : V) = 0 := by
    rw [hv, one_pow] at hpyth
    exact Submodule.coe_eq_zero.mpr (norm_eq_zero.mp (by nlinarith [norm_nonneg v']))
  rw [hv'_zero, add_zero] at hv_eq
  exact ⟨⟪e 0, v⟫_𝕜, by rwa [hv_eq, norm_smul, e.orthonormal.1 0, mul_one] at hv, hv_eq⟩

private lemma maxSeminorm_props {c α : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hα0 : 0 < α)
    (hα1 : α < Real.pi) {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V) :
    (∀ w : V, maxSeminorm c α e w = 0 → w = 0) ∧
      (∀ i : Fin (m + 1), maxSeminorm c α e (e i) = (c * Real.sin α) ^ (i : ℕ)) ∧
      IsMaximalBasis e (maxSeminorm c α e) ∧
      (∀ (i : Fin (m + 1)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪e k, u⟫_𝕜 = 0) →
        maxSeminorm c α e (e i) ≤ maxSeminorm c α e u → ∃ β : 𝕜, ‖β‖ = 1 ∧ u = β • e i) := by
  obtain ⟨hsin, _, _, _⟩ := trig_half_angle_identities hα0 hα1
  have hcsin : 0 < c * Real.sin α := mul_pos hc0 hsin
  induction m generalizing V with
  | zero =>
    obtain ⟨he0, _, huniq0⟩ := maxSeminorm_sphere_zero hc0 hc1 e
    refine ⟨fun v hv ↦ ?_, fun i ↦ by rw [Fin.eq_zero i, Fin.val_zero, pow_zero, he0],
      isMaximalBasis_fin_one e _, fun i u hu _ hge ↦ ?_⟩
    · have h0 : ‖⟪v, coordToVec e (maxVec c α 0 0)⟫_𝕜‖ ≤ 0 :=
        hv ▸ norm_inner_le_coordSeminorm e (L := maxVecs c α 0) (mem_maxVecs_iff.mpr ⟨0, rfl⟩) v
      rw [coordToVec_maxVec_zero, norm_inner_symm, ← (fin_one_repr_norm e v).2] at h0
      exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg v))
    · rw [Fin.eq_zero i] at hge ⊢; rw [he0] at hge; exact huniq0 u hu hge
  | succ m ih =>
    obtain ⟨ih_def, ih_basis, ih_max, ih_uniq⟩ := ih (tailOrthogonal e)
    obtain ⟨he0, hle_one, huniq0⟩ := maxSeminorm_sphere_zero hc0 hc1 e
    refine ⟨fun v hv ↦ ?_, fun i ↦ Fin.cases (by rw [Fin.val_zero, pow_zero, he0]) (fun j ↦ by
      rw [← coe_tailOrthogonal_apply e, maxSeminorm_tail hc0 hα0 hα1 e (tailOrthogonal e j),
        ih_basis j, Fin.val_succ, pow_succ']) i,
      (isMaximalBasis_succ_iff e _).mpr ⟨fun u hu ↦ ?_, ?_⟩, fun i u hu horth hge ↦ ?_⟩
    · have h0 : ‖⟪v, coordToVec e (maxVec c α (m + 1) 0)⟫_𝕜‖ ≤ 0 := hv ▸
        norm_inner_le_coordSeminorm e (L := maxVecs c α (m + 1)) (mem_maxVecs_iff.mpr ⟨0, rfl⟩) v
      have hv0 : ⟪e 0, v⟫_𝕜 = 0 := by
        rw [coordToVec_maxVec_zero, norm_inner_symm] at h0
        exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
      let v' : (𝕜 ∙ e 0)ᗮ := ⟨v, Submodule.mem_orthogonal_singleton_iff_inner_right.mpr hv0⟩
      have htail := maxSeminorm_tail hc0 hα0 hα1 e v'
      change maxSeminorm c α e v = _ at htail; rw [hv] at htail
      exact Submodule.coe_eq_zero.mpr (ih_def v' ((mul_eq_zero.mp htail.symm).resolve_left
        hcsin.ne'))
    · change maxSeminorm c α e u ≤ maxSeminorm c α e (e 0)
      rw [he0]; exact hle_one u (mem_sphere_zero_iff_norm.mp hu)
    · rw [isMaximalBasis_iff] at ih_max ⊢; intro i u hu horth
      simp only [Seminorm.comp_apply, Submodule.coe_subtype, maxSeminorm_tail hc0 hα0 hα1 e]
      exact mul_le_mul_of_nonneg_left (ih_max i u hu horth) hcsin.le
    · refine Fin.cases (fun _ hge0 ↦ by rw [he0] at hge0; exact huniq0 u hu hge0) (fun j horth'
        hge' ↦ tail_collinear_succ hu horth' fun u' hu'_coe hu' horth_u' ↦
          ih_uniq j u' hu' horth_u' (le_of_mul_le_mul_left ?_ hcsin)) i horth hge
      rwa [← maxSeminorm_tail hc0 hα0 hα1 e (tailOrthogonal e j),
        ← maxSeminorm_tail hc0 hα0 hα1 e u', hu'_coe, coe_tailOrthogonal_apply e]

private lemma exists_max_witness_coord {m : ℕ} (e : OrthonormalBasis (Fin (m + 1)) 𝕜 V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm 𝕜 V) (w : Fin (m + 1) → ℝ),
      w 0 = 1 ∧ (∀ u : V, f u = 0 → u = 0) ∧ IsMaximalBasis e f ∧
      (∀ (i : Fin (m + 1)) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪e k, u⟫_𝕜 = 0) →
        f (e i) ≤ f u → ∃ β : 𝕜, ‖β‖ = 1 ∧ u = β • e i) ∧
      (2 ^ (m + 1) - 1 - ε) * f (coordToVec e w) <
        ∑ i : Fin (m + 1), ‖⟪coordToVec e w, e i⟫_𝕜‖ * f (e i) := by
  let n : ℕ := m + 1
  let h : ℝ → ℝ := fun x ↦ ∑ i : Fin n, (2 * x) ^ (i : ℕ)
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.continuousAt_iff.mp ((by fun_prop : Continuous h).continuousAt (x := 1)) ε hε
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) (by linarith)
  have hhr : 2 ^ n - 1 - ε < h r := by
    have hdist : dist (h r) (h 1) < ε := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr1)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2)])
    have hh1 : h 1 = 2 ^ n - 1 := by
      simp only [h, mul_one]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (2 : ℝ) ^ k) n, geom_sum_eq (by norm_num) n]; ring
    rw [Real.dist_eq, hh1] at hdist; linarith [(abs_lt.mp hdist).1]
  let t : ℝ := Real.sqrt ((1 + r) / 2)
  have harg_pos : 0 < (1 + r) / 2 := by linarith
  have ht0 : 0 < t := Real.sqrt_pos_of_pos harg_pos
  have ht1 : t < 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt harg_pos.le (by linarith)
  let α : ℝ := 2 * Real.arcsin t
  have hα0 : 0 < α := by linarith [Real.arcsin_pos.mpr ht0]
  have hα1 : α < Real.pi := by linarith [Real.arcsin_lt_pi_div_two.mpr ht1]
  have hsin_sq : Real.sin (α / 2) ^ 2 = (1 + r) / 2 := by
    rw [show α / 2 = Real.arcsin t by dsimp [α]; ring, Real.sin_arcsin (by linarith) ht1.le,
      Real.sq_sqrt harg_pos.le]
  let c : ℝ := 2 * r / (1 + r)
  have hc0 : 0 < c := div_pos (by linarith) (by linarith)
  have hc1 : c < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  obtain ⟨_, htan, _, hprod⟩ := trig_half_angle_identities hα0 hα1
  obtain ⟨hdef, hbasis, hmax, huniq⟩ := maxSeminorm_props hc0 hc1 hα0 hα1 e
  let f := maxSeminorm c α e; let w := maxWitness α m
  have hfw : maxSeminorm c α e (coordToVec e w) = 1 := by
    refine coordSeminorm_eq_of_le_of_exists e zero_le_one (fun u hu ↦ ?_)
      ⟨maxVec c α m 0, mem_maxVecs_iff.mpr ⟨0, rfl⟩, ?_⟩
    · rcases mem_maxVecs_iff.mp hu with ⟨k, rfl⟩; rw [norm_inner_coordToVec]
      have hpull : (∑ i : Fin (m + 1), w i * maxVec c α m k i) =
          c ^ (k : ℕ) * ∑ i : Fin (m + 1), maxWitness α m i * maxUnitVec α m k i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; simp only [w, maxVec]; ring
      rw [hpull, dot_maxWitness_maxUnitVec hα0 hα1 m k, mul_one, abs_of_pos (pow_pos hc0 _)]
      exact pow_le_one₀ hc0.le hc1.le
    · rw [coordToVec_maxVec_zero, norm_inner_coordToVec_basis]; simp [w, maxWitness]
  refine ⟨f, w, by simp [w, maxWitness], hdef, hmax, huniq, ?_⟩
  rw [show f (coordToVec e w) = 1 from hfw, mul_one]
  refine hhr.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [norm_inner_coordToVec_basis]; dsimp only [w, maxWitness, f]
  rw [abs_of_pos (pow_pos htan _), hbasis i, ← mul_pow]; congr 1
  have : 1 + r ≠ 0 := by linarith
  calc
    (2 * r) = c * (2 * Real.sin (α / 2) ^ 2) := by rw [hsin_sq]; dsimp [c]; field_simp
    _ = Real.tan (α / 2) * (c * Real.sin α) := by rw [← hprod]; ring

/-- **Sharpness of `2 ^ n - 1` for $f$-maximal orthonormal bases** (`RCLike` generality): for any
`n ≥ 1`, any `Fin n`-indexed orthonormal basis `e` of `V`, and any `ε > 0`, there exist a
positive-definite `𝕜`-seminorm `f` on `V` and a nonzero `v : V` such that `e` is $f$-maximal,
unique up to `AreEquivalent`, and
`(2 ^ n - 1 - ε) * f v < ∑ i, ‖⟪v, e i⟫_𝕜‖ * f (e i)`. -/
theorem exists_isMaximalBasis_unique_lt {n : ℕ} (e : OrthonormalBasis (Fin n) 𝕜 V)
    (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm 𝕜 V) (v : V), v ≠ 0 ∧ (∀ w : V, f w = 0 → w = 0) ∧ IsMaximalBasis e f ∧
      (∀ b : OrthonormalBasis (Fin n) 𝕜 V, IsMaximalBasis b f ↔ AreEquivalent e b) ∧
      (2 ^ n - 1 - ε) * f v < ∑ i : Fin n, ‖⟪v, e i⟫_𝕜‖ * f (e i) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨f, w, hw0, hdef, hmax, huniq, hlt⟩ := exists_max_witness_coord e hε
    exact ⟨f, coordToVec e w, coordToVec_ne_zero e (hw0 ▸ one_ne_zero), hdef, hmax,
      fun b ↦ isMaximalBasis_iff_areEquivalent_of_unique hmax huniq b, hlt⟩

/-- **Simultaneous complex and real Euclidean sharpness of `2 ^ n - 1` for $f$-maximal bases**:
for any `n ≥ 1` and `ε > 0`, there exist a norm `f` on `EuclideanSpace ℂ (Fin n)` and a nonzero
`v : EuclideanSpace ℝ (Fin n)` such that the standard basis is the unique (up to equivalence)
$f$-maximal basis on `ℂⁿ`, `v` violates the $(2^n - 1 - \varepsilon)$ inverted triangle inequality
on `ℂⁿ`, and the real restriction of `f` along `ofRealLinearIsometry n` satisfies the same
properties on `ℝⁿ`. -/
theorem exists_isMaximalBasis_complex_lt {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : Seminorm ℂ (EuclideanSpace ℂ (Fin n))) (v : EuclideanSpace ℝ (Fin n)),
      v ≠ 0 ∧ (∀ w, f w = 0 → w = 0) ∧ IsMaximalBasis (EuclideanSpace.basisFun (Fin n) ℂ) f ∧
      (∀ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
        IsMaximalBasis b f ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℂ) b) ∧
      (2 ^ n - 1 - ε) * f (ofRealLinearIsometry n v) < ∑ i : Fin n,
        ‖⟪ofRealLinearIsometry n v, EuclideanSpace.basisFun (Fin n) ℂ i⟫_ℂ‖ *
          f (EuclideanSpace.basisFun (Fin n) ℂ i) ∧
      let fR : Seminorm ℝ (EuclideanSpace ℝ (Fin n)) :=
        (f.restrictScalars ℝ).comp (ofRealLinearIsometry n).toLinearMap
      (∀ w, fR w = 0 → w = 0) ∧ IsMaximalBasis (EuclideanSpace.basisFun (Fin n) ℝ) fR ∧
      (∀ b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        IsMaximalBasis b fR ↔ AreEquivalent (EuclideanSpace.basisFun (Fin n) ℝ) b) ∧
      (2 ^ n - 1 - ε) * fR v <
        ∑ i : Fin n, ‖⟪v, EuclideanSpace.basisFun (Fin n) ℝ i⟫_ℝ‖ *
          fR (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨f, w, hw0, hdef, hmax, huniq, hlt⟩ :=
      exists_max_witness_coord (EuclideanSpace.basisFun (Fin (m + 1)) ℂ) hε
    let fR := (f.restrictScalars ℝ).comp (ofRealLinearIsometry (m + 1)).toLinearMap
    have hmaxR : IsMaximalBasis (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) fR := by
      rw [isMaximalBasis_iff]; intro i u hu horth
      change _ ≤ f (ofRealLinearIsometry (m + 1) _); rw [ofRealLinearIsometry_basisFun]
      exact (isMaximalBasis_iff _ _).mp hmax i _
        (((ofRealLinearIsometry (m + 1)).norm_map u).trans hu) (restrictReal_orth horth)
    have huniqR : ∀ b, IsMaximalBasis b fR ↔
        AreEquivalent (EuclideanSpace.basisFun (Fin (m + 1)) ℝ) b :=
      isMaximalBasis_iff_areEquivalent_of_unique hmaxR fun i u hu horth hle ↦ by
        obtain ⟨α, hα, hcol⟩ := huniq i _
          (((ofRealLinearIsometry (m + 1)).norm_map u).trans hu)
          (restrictReal_orth horth) (by rwa [← ofRealLinearIsometry_basisFun])
        exact restrictReal_collinear hα hcol
    let v : EuclideanSpace ℝ (Fin (m + 1)) := realCoordVec w
    have hlt_C : (2 ^ (m + 1) - 1 - ε) * f (ofRealLinearIsometry (m + 1) v) <
        ∑ i : Fin (m + 1), ‖⟪ofRealLinearIsometry (m + 1) v,
          EuclideanSpace.basisFun (Fin (m + 1)) ℂ i⟫_ℂ‖ *
          f (EuclideanSpace.basisFun (Fin (m + 1)) ℂ i) := by
      rw [ofRealLinearIsometry_realCoordVec]; exact hlt
    refine ⟨f, v, realCoordVec_ne_zero (hw0 ▸ one_ne_zero), hdef, hmax,
      fun b ↦ isMaximalBasis_iff_areEquivalent_of_unique hmax huniq b, hlt_C,
      restrictReal_eq_zero_imp hdef, hmaxR, huniqR, ?_⟩
    rwa [restrictReal_sum_eq]

end MaximalLowerBounds

end Papers.arxiv_2303_03210
