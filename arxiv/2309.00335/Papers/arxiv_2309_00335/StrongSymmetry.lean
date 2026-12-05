module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hironobu Yoshida, "Uniqueness of steady
   states of Gorini-Kossakowski-Sudarshan-Lindblad equations: a simple proof", arXiv:2309.00335
   (v1), https://arxiv.org/abs/2309.00335v1, DOI: https://doi.org/10.1103/PhysRevA.109.022218.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00335.Basic
public import Papers.arxiv_2309_00335.MainTheorem
public import Mathlib.Algebra.Algebra.Spectrum.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Strong Symmetry and Sector Uniqueness of Steady States

This module formalizes strong symmetries of finite-dimensional Gorini-Kossakowski-Sudarshan-Lindblad
(GKSL) equations, the unitary spectral decomposition into symmetry sectors, the Buča-Prosen
invariant-subspace and sector-existence theorem, and uniqueness within each symmetry sector.

## Main declarations

* `Papers.arxiv_2309_00335.IsStrongSymmetry`: strong symmetry predicate (`eq:strong_symmetry`),
  requiring a unitary operator $S$ commuting with $H$ and all $L_m$.
* `Papers.arxiv_2309_00335.sectorSubmodule` and `Papers.arxiv_2309_00335.commutantSubalgebra`:
  the operator sectors $\mathcal{B}_{\alpha,\beta}$ and the commutant subalgebra of $S$.
* `Papers.arxiv_2309_00335.exists_unitary_conj_diagonal_of_mem_unitary`,
  `Papers.arxiv_2309_00335.spectrum_eq_range_eigenvalues`,
  `Papers.arxiv_2309_00335.directSum_sectorSubmodule`, and
  `Papers.arxiv_2309_00335.mem_commutantSubalgebra_iff_sum_diag_sectors`: unitary
  diagonalization, direct-sum decomposition into $\mathcal{B}_{\alpha,\beta}$, and Footnote 3.
* `Papers.arxiv_2309_00335.lindbladian_mapsTo_sectorSubmodule` and
  `Papers.arxiv_2309_00335.exists_isNESS_mem_sectorSubmodule`: Buča-Prosen theorem
  (Theorem 5), showing $\hat{\mathcal{L}}(\mathcal{B}_{\alpha,\beta}) \subseteq
  \mathcal{B}_{\alpha,\beta}$ and existence of a NESS in each diagonal sector
  $\mathcal{B}_{\alpha,\alpha}$.
* `Papers.arxiv_2309_00335.sectorProjector`: orthogonal projector onto the $\alpha$-eigenspace
  of $S$.
* `Papers.arxiv_2309_00335.unique_isNESS_in_sector_and_posDef`: Corollary 6 (`cor:sym_1`),
  uniqueness of the NESS in $\mathcal{B}_{\alpha,\alpha}$ and strict positivity on
  $\mathcal{H}_\alpha$.
* `Papers.arxiv_2309_00335.unique_isNESS_in_sector_eq_projector_div_dim`: Corollary 7
  (`cor:sym_2`), uniqueness and explicit formula $P_\alpha / \dim \mathcal{H}_\alpha$ when all
  $L_m$ are Hermitian.

## Source correspondence

* Section 3 (`eq:strong_symmetry`, Theorem 5, Footnote 3, `cor:sym_1`, `cor:sym_2`): strong
  symmetries, sector decomposition, Buča-Prosen theorem, and sector-wise uniqueness.
* Formalized from `arXiv:2309.00335v1` (`uniqueness_Lindblad.tex`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder Matrix InnerProductSpace

namespace Papers.arxiv_2309_00335

section Definitions

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- **Definition 4 (`eq:strong_symmetry`)**: A unitary matrix `S : Matrix n n ℂ` is a strong
symmetry of `(H, L)` if `S` commutes with `H` and with every Lindblad operator `L m`. -/
def IsStrongSymmetry (H : Matrix n n ℂ) (L : ι → Matrix n n ℂ)
    (S : Matrix n n ℂ) : Prop :=
  S ∈ unitary (Matrix n n ℂ) ∧ Commute S H ∧ ∀ m, Commute S (L m)

lemma isStrongSymmetry_iff {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ}
    {S : Matrix n n ℂ} :
    IsStrongSymmetry H L S ↔ S ∈ unitary (Matrix n n ℂ) ∧ Commute S H ∧ ∀ m, Commute S (L m) :=
  Iff.rfl

lemma IsStrongSymmetry.mem_unitary {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ}
    {S : Matrix n n ℂ} (hS : IsStrongSymmetry H L S) : S ∈ unitary (Matrix n n ℂ) :=
  hS.1

lemma IsStrongSymmetry.commute_hamiltonian {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ}
    {S : Matrix n n ℂ} (hS : IsStrongSymmetry H L S) : Commute S H :=
  hS.2.1

lemma IsStrongSymmetry.commute_lindblad {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ}
    {S : Matrix n n ℂ} (hS : IsStrongSymmetry H L S) (m : ι) : Commute S (L m) :=
  hS.2.2 m

/-- Any unitary matrix `S` commuting with `A` also commutes with `Aᴴ`. -/
theorem commute_conjTranspose_of_mem_unitary {S A : Matrix n n ℂ}
    (hS : S ∈ unitary (Matrix n n ℂ)) (hSA : Commute S A) : Commute S Aᴴ := by
  have h1 : Sᴴ * S = 1 := Unitary.coe_star_mul_self ⟨S, hS⟩
  have h2 : S * Sᴴ = 1 := Unitary.coe_mul_star_self ⟨S, hS⟩
  have hadj : Aᴴ * Sᴴ = Sᴴ * Aᴴ := by
    simpa [Matrix.conjTranspose_mul] using congr_arg Matrix.conjTranspose hSA.eq
  rw [Commute, SemiconjBy]
  calc
    S * Aᴴ = S * Aᴴ * (Sᴴ * S) := by rw [h1, Matrix.mul_one]
    _ = S * (Aᴴ * Sᴴ) * S := by simp only [Matrix.mul_assoc]
    _ = S * (Sᴴ * Aᴴ) * S := by rw [hadj]
    _ = (S * Sᴴ) * Aᴴ * S := by simp only [Matrix.mul_assoc]
    _ = Aᴴ * S := by rw [h2, Matrix.one_mul]

lemma IsStrongSymmetry.commute_conjTranspose_lindblad {H : Matrix n n ℂ}
    {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ} (hS : IsStrongSymmetry H L S) (m : ι) :
    Commute S (L m)ᴴ :=
  commute_conjTranspose_of_mem_unitary hS.mem_unitary (hS.commute_lindblad m)

/-- The `(α, β)`-symmetry sector `sectorSubmodule S α β` consists of operators `X` satisfying
`S * X = α • X` and `X * S = β • X`. -/
def sectorSubmodule (S : Matrix n n ℂ) (α β : ℂ) : Submodule ℂ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | S * X = α • X ∧ X * S = β • X}
  add_mem' {X Y} hX hY :=
    ⟨by rw [Matrix.mul_add, hX.1, hY.1, smul_add], by rw [Matrix.add_mul, hX.2, hY.2, smul_add]⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' c {X} hX :=
    ⟨by rw [Matrix.mul_smul, hX.1, smul_comm], by rw [Matrix.smul_mul, hX.2, smul_comm]⟩

@[simp]
lemma mem_sectorSubmodule_iff {S : Matrix n n ℂ} {α β : ℂ} {X : Matrix n n ℂ} :
    X ∈ sectorSubmodule S α β ↔ S * X = α • X ∧ X * S = β • X :=
  Iff.rfl

/-- The commutant subalgebra of `S` in `Matrix n n ℂ`. -/
def commutantSubalgebra (S : Matrix n n ℂ) : Subalgebra ℂ (Matrix n n ℂ) where
  carrier := {X : Matrix n n ℂ | Commute S X}
  mul_mem' hX hY := hX.mul_right hY
  one_mem' := Commute.one_right S
  add_mem' hX hY := hX.add_right hY
  zero_mem' := Commute.zero_right S
  algebraMap_mem' c := (Algebra.commutes c S).symm

@[simp]
lemma mem_commutantSubalgebra_iff {S X : Matrix n n ℂ} :
    X ∈ commutantSubalgebra S ↔ Commute S X :=
  Iff.rfl

end Definitions

section UnitaryDiagonalization

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma inner_mulVec_unitary {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ))
    (x y : EuclideanSpace ℂ n) :
    ⟪WithLp.toLp 2 (S *ᵥ x.ofLp), WithLp.toLp 2 (S *ᵥ y.ofLp)⟫_ℂ = ⟪x, y⟫_ℂ := by
  have h1 : Sᴴ * S = 1 := Unitary.coe_star_mul_self ⟨S, hS⟩
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.star_mulVec]
  rw [dotProduct_comm (S *ᵥ y.ofLp), Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, h1,
    Matrix.vecMul_one, dotProduct_comm]

private lemma exists_orthonormalBasis_eigenvectors_of_inv
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) :
    ∀ (k : ℕ) (W : Submodule ℂ (EuclideanSpace ℂ n)),
      Module.finrank ℂ W = k →
      (∀ w ∈ W, WithLp.toLp 2 (S *ᵥ w.ofLp) ∈ W) →
      ∃ (b : OrthonormalBasis (Fin k) ℂ W) (μ : Fin k → ℂ),
        (∀ i : Fin k, WithLp.toLp 2 (S *ᵥ (b i : EuclideanSpace ℂ n).ofLp) =
          μ i • (b i : EuclideanSpace ℂ n)) ∧
        (∀ i : Fin k, star (μ i) * μ i = 1) := by
  let T : EuclideanSpace ℂ n →ₗ[ℂ] EuclideanSpace ℂ n :=
    { toFun := fun x ↦ WithLp.toLp 2 (S *ᵥ x.ofLp)
      map_add' := fun x y ↦ by
        ext i; change (S *ᵥ (x.ofLp + y.ofLp)) i = _; simp [Matrix.mulVec_add]
      map_smul' := fun c x ↦ by
        ext i; change (S *ᵥ (c • x.ofLp)) i = _; simp [Matrix.mulVec_smul] }
  have hT_inner : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ := inner_mulVec_unitary hS
  have hT_inj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    exact inner_self_eq_zero.mp ((hT_inner x x).symm.trans (by rw [hx, inner_zero_left]))
  intro k
  induction k with
  | zero =>
    intro W hk _
    have : Subsingleton W := Module.finrank_zero_iff.mp hk
    let b : OrthonormalBasis (Fin 0) ℂ W :=
      (Module.Basis.empty W : Module.Basis (Fin 0) ℂ W).toOrthonormalBasis
        ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    exact ⟨b, Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro W hk hW
    have hW_nontriv : Nontrivial W :=
      Module.nontrivial_of_finrank_pos (by rw [hk]; exact Nat.succ_pos k)
    obtain ⟨μ₀, hμ₀⟩ := Module.End.exists_eigenvalue (T.restrict hW)
    obtain ⟨v₀, hv₀_eig, hv₀_ne⟩ := hμ₀.exists_hasEigenvector
    have hv₀_eq : T (v₀ : EuclideanSpace ℂ n) = μ₀ • (v₀ : EuclideanSpace ℂ n) :=
      congr_arg Subtype.val (Module.End.mem_genEigenspace_one.mp hv₀_eig)
    have hnv : ‖(v₀ : EuclideanSpace ℂ n)‖ ≠ 0 :=
      norm_ne_zero_iff.mpr fun h0 ↦ hv₀_ne (Subtype.ext h0)
    let v : EuclideanSpace ℂ n := (‖(v₀ : EuclideanSpace ℂ n)‖ : ℂ)⁻¹ • (v₀ : EuclideanSpace ℂ n)
    have hvW : v ∈ W := W.smul_mem _ v₀.2
    have hv_norm : ‖v‖ = 1 := by
      dsimp only [v]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ hnv]
    have hv_inner : ⟪v, v⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hv_norm]; simp
    have hv_eig : T v = μ₀ • v := by
      dsimp only [v]; rw [map_smul, hv₀_eq, smul_comm]
    have hμ₀_unit : star μ₀ * μ₀ = 1 := by
      have h1 : ⟪T v, T v⟫_ℂ = 1 := (hT_inner v v).trans hv_inner
      rw [hv_eig, inner_smul_left, inner_smul_right, hv_inner, mul_one] at h1
      exact h1
    let W' : Submodule ℂ (EuclideanSpace ℂ n) := Submodule.span ℂ {v}
    have hW'_le : W' ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hvW
    have hW'_inv : ∀ w ∈ W', T w ∈ W' := by
      intro w hw
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hw
      rw [map_smul, hv_eig, ← mul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * μ₀, rfl⟩
    let W₁ : Submodule ℂ (EuclideanSpace ℂ n) := W ⊓ W'ᗮ
    have hW₁_inv : ∀ z ∈ W₁, T z ∈ W₁ := by
      intro z hz
      refine ⟨hW z hz.1, ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro u hu
      have hTW'_surj : Function.Surjective (T.restrict hW'_inv) :=
        LinearMap.injective_iff_surjective.mp
          (fun a b hab ↦ Subtype.ext (hT_inj (congr_arg Subtype.val hab)))
      obtain ⟨y, hy⟩ := hTW'_surj ⟨u, hu⟩
      have hy_eq : T (y : EuclideanSpace ℂ n) = u := congr_arg Subtype.val hy
      rw [← hy_eq, hT_inner]
      exact ((Submodule.mem_orthogonal W' _).mp hz.2) y y.2
    have hsup : W' ⊔ W₁ = W := by
      refine le_antisymm (sup_le hW'_le inf_le_left) fun w hw ↦ ?_
      rw [show w = ⟪v, w⟫_ℂ • v + (w - ⟪v, w⟫_ℂ • v) by abel]
      refine Submodule.add_mem_sup (Submodule.mem_span_singleton.mpr ⟨⟪v, w⟫_ℂ, rfl⟩)
        ⟨W.sub_mem hw (W.smul_mem _ hvW), ?_⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal]
      intro u hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu
      rw [inner_smul_left, inner_sub_right, inner_smul_right, hv_inner, mul_one, sub_self, mul_zero]
    have hinf : W' ⊓ W₁ = ⊥ := by
      rw [eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
      exact inner_self_eq_zero.mp (((Submodule.mem_orthogonal W' _).mp hx.2.2) x hx.1)
    have hfinW₁ : Module.finrank ℂ W₁ = k := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W' W₁
      rw [hsup, hinf, hk, finrank_span_singleton (fun h0 ↦ by simp [h0] at hv_norm),
        finrank_bot, add_zero] at hsum
      omega
    obtain ⟨b₁, μ₁, hb₁_eig, hb₁_unit⟩ := ih W₁ hfinW₁ hW₁_inv
    let e : Fin (k + 1) → W := Fin.cases ⟨v, hvW⟩ fun i ↦ ⟨(b₁ i : EuclideanSpace ℂ n), (b₁ i).2.1⟩
    have he_orth : Orthonormal ℂ e := by
      rw [orthonormal_iff_ite]
      refine Fin.cases ?_ (fun i ↦ ?_)
      · refine Fin.cases ?_ (fun j ↦ ?_)
        · simp only [e, Fin.cases_zero, ↓reduceIte]; exact hv_inner
        · have h0 : ⟪v, (b₁ j : EuclideanSpace ℂ n)⟫_ℂ = 0 :=
            ((Submodule.mem_orthogonal W' _).mp (b₁ j).2.2) v
              (Submodule.subset_span (Set.mem_singleton v))
          simp only [e, Fin.cases_zero, Fin.cases_succ, (Fin.succ_ne_zero j).symm, ↓reduceIte]
          exact h0
      · refine Fin.cases ?_ (fun j ↦ ?_)
        · have h0 : ⟪v, (b₁ i : EuclideanSpace ℂ n)⟫_ℂ = 0 :=
            ((Submodule.mem_orthogonal W' _).mp (b₁ i).2.2) v
              (Submodule.subset_span (Set.mem_singleton v))
          have h0' : ⟪(b₁ i : EuclideanSpace ℂ n), v⟫_ℂ = 0 := by
            rw [← inner_conj_symm, h0, map_zero]
          simp only [e, Fin.cases_zero, Fin.cases_succ, Fin.succ_ne_zero i, ↓reduceIte]
          exact h0'
        · simp only [e, Fin.cases_succ, Fin.succ_inj]
          exact orthonormal_iff_ite.mp b₁.orthonormal i j
    have hcard : Fintype.card (Fin (k + 1)) = Module.finrank ℂ W := by rw [Fintype.card_fin, hk]
    let b : OrthonormalBasis (Fin (k + 1)) ℂ W :=
      (basisOfOrthonormalOfCardEqFinrank he_orth hcard).toOrthonormalBasis
        (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact he_orth)
    refine ⟨b, Fin.cases μ₀ μ₁, fun i ↦ ?_, fun i ↦ Fin.cases hμ₀_unit hb₁_unit i⟩
    have hbi : (b i : EuclideanSpace ℂ n) = (e i : EuclideanSpace ℂ n) := by
      have hbi' : b i = e i := by
        simp only [b, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
      exact congr_arg Subtype.val hbi'
    rw [hbi]
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [e, Fin.cases_zero]; exact hv_eig
    · simp only [e, Fin.cases_succ]; exact hb₁_eig j

/-- Every unitary matrix `S : Matrix n n ℂ` is unitarily diagonalizable with eigenvalues on the
unit circle. -/
theorem exists_unitary_conj_diagonal_of_mem_unitary
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) :
    ∃ (U : unitary (Matrix n n ℂ)) (lam : n → ℂ),
      (∀ i, star (lam i) * lam i = 1) ∧
      (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam := by
  have hfin : Module.finrank ℂ (⊤ : Submodule ℂ (EuclideanSpace ℂ n)) = Fintype.card n := by
    simp [finrank_top, finrank_euclideanSpace]
  obtain ⟨b, μ, hb_eig, hb_unit⟩ :=
    exists_orthonormalBasis_eigenvectors_of_inv hS (Fintype.card n) ⊤ hfin (fun _ _ ↦ trivial)
  let eqv : n ≃ Fin (Fintype.card n) := Fintype.equivFin n
  let u : n → EuclideanSpace ℂ n := fun j ↦ (b (eqv j) : EuclideanSpace ℂ n)
  let lam : n → ℂ := fun j ↦ μ (eqv j)
  have hu_orth : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro i j
    simpa [u, eqv.injective.eq_iff] using orthonormal_iff_ite.mp b.orthonormal (eqv i) (eqv j)
  let U_mat : Matrix n n ℂ := Matrix.of fun i j ↦ (u j).ofLp i
  have hU_mul : U_matᴴ * U_mat = 1 := by
    ext j₁ j₂
    have horth := orthonormal_iff_ite.mp hu_orth j₁ j₂
    simp only [U_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.one_apply] at horth ⊢
    rw [← horth]
    exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
  have hU_surj : Function.Surjective (Matrix.mulVecLin U_mat) := by
    rw [← LinearMap.injective_iff_surjective]
    intro x y hxy
    have h1 : (U_matᴴ * U_mat) *ᵥ x = (U_matᴴ * U_mat) *ᵥ y := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      exact congr_arg (U_matᴴ *ᵥ ·) hxy
    simpa [hU_mul] using h1
  let Y : Matrix n n ℂ := Matrix.of fun i j ↦ (hU_surj (Pi.single j 1)).choose i
  have hUY : U_mat * Y = 1 := by
    ext i j
    have hc := congr_fun (hU_surj (Pi.single j 1)).choose_spec i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] at hc
    simp only [Y, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    exact hc
  have hY_eq : Y = U_matᴴ := by
    calc Y = (U_matᴴ * U_mat) * Y := by rw [hU_mul, Matrix.one_mul]
      _ = U_matᴴ * (U_mat * Y) := Matrix.mul_assoc _ _ _
      _ = U_matᴴ := by rw [hUY, Matrix.mul_one]
  have hU_mul_right : U_mat * U_matᴴ = 1 := hY_eq ▸ hUY
  refine ⟨⟨U_mat, hU_mul, hU_mul_right⟩, lam, fun i ↦ hb_unit (eqv i), ?_⟩
  ext j₁ j₂
  have hinner : ⟪u j₁, WithLp.toLp 2 (S *ᵥ (u j₂).ofLp)⟫_ℂ =
      if j₁ = j₂ then lam j₂ else 0 := by
    rw [hb_eig (eqv j₂), inner_smul_right, orthonormal_iff_ite.mp hu_orth j₁ j₂]
    split_ifs <;> simp [lam]
  have hcalc : (U_matᴴ * S * U_mat) j₁ j₂ = ⟪u j₁, WithLp.toLp 2 (S *ᵥ (u j₂).ofLp)⟫_ℂ := by
    simp only [U_mat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Matrix.mulVec, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ by ac_rfl
  by_cases h : j₁ = j₂
  · subst h; rw [hcalc, hinner]; simp [lam]
  · rw [hcalc, hinner, Matrix.diagonal_apply]; simp [h]

/-- The spectrum of a unitarily diagonalized matrix equals the range of its diagonal entries. -/
theorem spectrum_eq_range_eigenvalues
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam) :
    spectrum ℂ S = Set.range lam := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU1 : U_matᴴ * U_mat = 1 := Unitary.coe_star_mul_self U
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  ext α
  rw [spectrum.mem_iff]
  have hconj : U_matᴴ * (algebraMap ℂ (Matrix n n ℂ) α - S) * U_mat =
      Matrix.diagonal (fun i ↦ α - lam i) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hdiag]
    have halg : algebraMap ℂ (Matrix n n ℂ) α = α • (1 : Matrix n n ℂ) := by
      ext i j; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    rw [halg, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU1]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> simp
  have hunit_iff : IsUnit (algebraMap ℂ (Matrix n n ℂ) α - S) ↔
      IsUnit (Matrix.diagonal (fun i ↦ α - lam i)) := by
    rw [← hconj, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_mul, Matrix.det_mul]
    have hdetU : IsUnit (U_matᴴ.det * U_mat.det) := by
      rw [← Matrix.det_mul, hU1, Matrix.det_one]; exact isUnit_one
    have hdetU_conj : IsUnit U_matᴴ.det := (IsUnit.mul_iff.mp hdetU).1
    have hdetU_self : IsUnit U_mat.det := (IsUnit.mul_iff.mp hdetU).2
    refine ⟨fun h ↦ (hdetU_conj.mul h).mul hdetU_self, fun h ↦ ?_⟩
    have h1 : IsUnit (U_mat.det * (U_matᴴ.det * (algebraMap ℂ (Matrix n n ℂ) α - S).det *
        U_mat.det) * U_matᴴ.det) := (hdetU_self.mul h).mul hdetU_conj
    have hdet1 : U_mat.det * U_matᴴ.det = 1 := by rw [← Matrix.det_mul, hU2, Matrix.det_one]
    have hdet2 : U_matᴴ.det * U_mat.det = 1 := by rw [← Matrix.det_mul, hU1, Matrix.det_one]
    have hring : U_mat.det * (U_matᴴ.det * (algebraMap ℂ (Matrix n n ℂ) α - S).det *
        U_mat.det) * U_matᴴ.det =
        (U_mat.det * U_matᴴ.det) * (algebraMap ℂ (Matrix n n ℂ) α - S).det *
        (U_mat.det * U_matᴴ.det) := by ring
    rwa [hring, hdet1, one_mul, mul_one] at h1
  rw [hunit_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp [sub_eq_zero, eq_comm]

private lemma unitary_conj_diagonal_symm
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam) :
    S * (U : Matrix n n ℂ) = (U : Matrix n n ℂ) * Matrix.diagonal lam ∧
      (U : Matrix n n ℂ)ᴴ * S = Matrix.diagonal lam * (U : Matrix n n ℂ)ᴴ := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  refine ⟨?_, ?_⟩
  · calc
      S * U_mat = (U_mat * U_matᴴ) * S * U_mat := by rw [hU2, Matrix.one_mul]
      _ = U_mat * (U_matᴴ * S * U_mat) := by simp only [Matrix.mul_assoc]
      _ = U_mat * Matrix.diagonal lam := by rw [hdiag]
  · calc
      U_matᴴ * S = U_matᴴ * S * (U_mat * U_matᴴ) := by rw [hU2, Matrix.mul_one]
      _ = (U_matᴴ * S * U_mat) * U_matᴴ := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal lam * U_matᴴ := by rw [hdiag]

end UnitaryDiagonalization

section SectorDecomposition

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The `α`-eigenspace of `S : Matrix n n ℂ` inside `EuclideanSpace ℂ n`. -/
noncomputable def eigenspaceSubmodule (S : Matrix n n ℂ) (α : ℂ) :
    Submodule ℂ (EuclideanSpace ℂ n) where
  carrier := {x : EuclideanSpace ℂ n | S *ᵥ x.ofLp = α • x.ofLp}
  add_mem' {x y} hx hy := by
    change S *ᵥ (x.ofLp + y.ofLp) = α • (x.ofLp + y.ofLp)
    rw [Matrix.mulVec_add, hx, hy, smul_add]
  zero_mem' := by change S *ᵥ 0 = α • (0 : n → ℂ); simp
  smul_mem' c {x} hx := by
    change S *ᵥ (c • x.ofLp) = α • (c • x.ofLp)
    rw [Matrix.mulVec_smul, hx, smul_comm]

omit [DecidableEq n] in
@[simp]
lemma mem_eigenspaceSubmodule_iff {S : Matrix n n ℂ} {α : ℂ} {x : EuclideanSpace ℂ n} :
    x ∈ eigenspaceSubmodule S α ↔ S *ᵥ x.ofLp = α • x.ofLp :=
  Iff.rfl

/-- The orthogonal projector `sectorProjector S α` onto the `α`-eigenspace of `S`. -/
noncomputable def sectorProjector (S : Matrix n n ℂ) (α : ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦
    ((eigenspaceSubmodule S α).starProjection (WithLp.toLp 2 (Pi.single j 1))).ofLp i

private lemma sectorProjector_mulVec (S : Matrix n n ℂ) (α : ℂ) (x : EuclideanSpace ℂ n) :
    WithLp.toLp 2 (sectorProjector S α *ᵥ x.ofLp) = (eigenspaceSubmodule S α).starProjection x := by
  ext i
  have hx_eq : x = ∑ j : n, x.ofLp j • WithLp.toLp 2 (Pi.single j (1 : ℂ)) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hx_eq, map_sum]
  simp [sectorProjector, Matrix.mulVec, dotProduct, mul_comm]

/-- In any unitary eigenbasis `U` diagonalizing `S` with eigenvalues `lam`, `sectorProjector S α`
equals `U * diagonal (fun i ↦ if lam i = α then 1 else 0) * Uᴴ`. -/
theorem sectorProjector_eq_unitary_conj_diagonal
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam) (α : ℂ) :
    sectorProjector S α =
      (U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0) *
        (U : Matrix n n ℂ)ᴴ := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0)
  let P_mat : Matrix n n ℂ := U_mat * D * U_matᴴ
  let Eα : Submodule ℂ (EuclideanSpace ℂ n) := eigenspaceSubmodule S α
  have hP_proj : ∀ x : EuclideanSpace ℂ n,
      WithLp.toLp 2 (P_mat *ᵥ x.ofLp) = Eα.starProjection x := by
    intro x
    let p : EuclideanSpace ℂ n := WithLp.toLp 2 (P_mat *ᵥ x.ofLp)
    have hp_mem : p ∈ Eα := by
      rw [mem_eigenspaceSubmodule_iff]
      have hdiag_mul : Matrix.diagonal lam * D = α • D := by
        ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.smul_apply,
          Matrix.diagonal_apply, smul_eq_mul]
        split_ifs <;> simp_all
      have hSU : S * U_mat = U_mat * Matrix.diagonal lam := (unitary_conj_diagonal_symm hdiag).1
      have hSP : S * P_mat = α • P_mat := by
        calc
          S * P_mat = (S * U_mat) * D * U_matᴴ := by simp only [P_mat, Matrix.mul_assoc]
          _ = U_mat * (Matrix.diagonal lam * D) * U_matᴴ := by
            rw [hSU]; simp only [Matrix.mul_assoc]
          _ = α • P_mat := by rw [hdiag_mul, Matrix.mul_smul, Matrix.smul_mul]
      change S *ᵥ (P_mat *ᵥ x.ofLp) = α • (P_mat *ᵥ x.ofLp)
      rw [Matrix.mulVec_mulVec, hSP, Matrix.smul_mulVec]
    have hxp_orth : x - p ∈ Eαᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have hu_eig : S *ᵥ u.ofLp = α • u.ofLp := hu
      let y : n → ℂ := U_matᴴ *ᵥ u.ofLp
      have hy_supp : ∀ i : n, lam i ≠ α → y i = 0 := by
        intro i hi
        have h1 : Matrix.diagonal lam *ᵥ y = α • y := by
          calc
            Matrix.diagonal lam *ᵥ y = (U_matᴴ * S * U_mat) *ᵥ (U_matᴴ *ᵥ u.ofLp) := by
              rw [hdiag]
            _ = (U_matᴴ * S * (U_mat * U_matᴴ)) *ᵥ u.ofLp := by
              simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
            _ = U_matᴴ *ᵥ (S *ᵥ u.ofLp) := by
              rw [hU2, Matrix.mul_one, Matrix.mulVec_mulVec]
            _ = α • y := by rw [hu_eig, Matrix.mulVec_smul]
        have h2 := congr_fun h1 i
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
        exact (mul_eq_zero.mp (by linear_combination h2 : (lam i - α) * y i = 0)).resolve_left
          (sub_ne_zero.mpr hi)
      have hPu : P_mat *ᵥ u.ofLp = u.ofLp := by
        have hDy : D *ᵥ y = y := by
          ext i; by_cases h1 : lam i = α
          · simp [D, Matrix.mulVec_diagonal, h1]
          · simp [D, Matrix.mulVec_diagonal, h1, hy_supp i h1]
        calc
          P_mat *ᵥ u.ofLp = U_mat *ᵥ (D *ᵥ y) := by simp only [P_mat, y, ← Matrix.mulVec_mulVec]
          _ = (U_mat * U_matᴴ) *ᵥ u.ofLp := by rw [hDy, Matrix.mulVec_mulVec]
          _ = u.ofLp := by rw [hU2, Matrix.one_mulVec]
      have hPherm : P_matᴴ = P_mat := by
        have hDh : Dᴴ = D := by
          ext i j; simp only [D, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          split_ifs <;> simp_all
        simp [P_mat, Matrix.conjTranspose_mul, hDh, Matrix.mul_assoc]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, p]
      change (x.ofLp - P_mat *ᵥ x.ofLp) ⬝ᵥ star u.ofLp = 0
      rw [dotProduct_comm, dotProduct_sub, Matrix.dotProduct_mulVec,
        ← Matrix.conjTranspose_conjTranspose P_mat, hPherm, ← Matrix.star_mulVec, hPu, sub_self]
    exact (Eα.eq_starProjection_of_mem_orthogonal' hp_mem hxp_orth (by abel)).symm
  ext i j
  have h1 := congr_arg (fun z : EuclideanSpace ℂ n ↦ z.ofLp i)
    (hP_proj (WithLp.toLp 2 (Pi.single j 1)))
  rw [← sectorProjector_mulVec] at h1
  simpa [Matrix.mulVec_single] using h1.symm

/-- `sectorProjector S α` lies in the diagonal sector `sectorSubmodule S α α`. -/
theorem sectorProjector_mem_sectorSubmodule
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) (α : ℂ) :
    sectorProjector S α ∈ sectorSubmodule S α α := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0)
  have hSU : S * U_mat = U_mat * Matrix.diagonal lam := (unitary_conj_diagonal_symm hdiag).1
  have hUS : U_matᴴ * S = Matrix.diagonal lam * U_matᴴ := (unitary_conj_diagonal_symm hdiag).2
  have h1 : Matrix.diagonal lam * D = α • D := by
    ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]; split_ifs <;> simp_all
  have h2 : D * Matrix.diagonal lam = α • D := by
    ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]; split_ifs <;> simp_all
  rw [sectorProjector_eq_unitary_conj_diagonal hdiag α, mem_sectorSubmodule_iff]
  exact ⟨by calc S * (U_mat * D * U_matᴴ) = (S * U_mat) * D * U_matᴴ := by simp [Matrix.mul_assoc]
      _ = U_mat * (Matrix.diagonal lam * D) * U_matᴴ := by rw [hSU]; simp [Matrix.mul_assoc]
      _ = α • (U_mat * D * U_matᴴ) := by rw [h1, Matrix.mul_smul, Matrix.smul_mul],
    by calc U_mat * D * U_matᴴ * S = U_mat * D * (U_matᴴ * S) := by simp [Matrix.mul_assoc]
      _ = U_mat * (D * Matrix.diagonal lam) * U_matᴴ := by rw [hUS]; simp [Matrix.mul_assoc]
      _ = α • (U_mat * D * U_matᴴ) := by rw [h2, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- `sectorProjector S α` is idempotent for any unitary `S`. -/
theorem sectorProjector_mul_self
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) (α : ℂ) :
    sectorProjector S α * sectorProjector S α = sectorProjector S α := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  let D : Matrix n n ℂ := Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0)
  have hU1 : U_matᴴ * U_mat = 1 := Unitary.coe_star_mul_self U
  have hD : D * D = D := by
    ext i j; simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]; split_ifs <;> simp
  rw [sectorProjector_eq_unitary_conj_diagonal hdiag α]
  calc U_mat * D * U_matᴴ * (U_mat * D * U_matᴴ) =
      U_mat * D * (U_matᴴ * U_mat) * D * U_matᴴ := by simp only [Matrix.mul_assoc]
    _ = U_mat * (D * D) * U_matᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U_mat * D * U_matᴴ := by rw [hD]

/-- `sectorProjector S α` is Hermitian for any unitary `S`. -/
theorem sectorProjector_isHermitian
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) (α : ℂ) :
    (sectorProjector S α).IsHermitian := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS
  rw [sectorProjector_eq_unitary_conj_diagonal hdiag α]
  have hD : (Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0))ᴴ =
      Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0) := by
    ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  change ((U : Matrix n n ℂ) * Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0) *
    (U : Matrix n n ℂ)ᴴ)ᴴ = _
  simp [Matrix.conjTranspose_mul, hD, Matrix.mul_assoc]

/-- Distinct sector projectors are orthogonal: `sectorProjector S α * sectorProjector S β = 0`
whenever `α ≠ β`. -/
theorem sectorProjector_mul_of_ne
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) {α β : ℂ} (hne : α ≠ β) :
    sectorProjector S α * sectorProjector S β = 0 := by
  have hPα := sectorProjector_mem_sectorSubmodule hS α
  have hPβ := sectorProjector_mem_sectorSubmodule hS β
  have h1 : α • (sectorProjector S α * sectorProjector S β) =
      β • (sectorProjector S α * sectorProjector S β) := by
    calc
      α • (sectorProjector S α * sectorProjector S β) =
          (α • sectorProjector S α) * sectorProjector S β := by rw [Matrix.smul_mul]
      _ = (sectorProjector S α * S) * sectorProjector S β := by rw [hPα.2]
      _ = sectorProjector S α * (S * sectorProjector S β) := by rw [Matrix.mul_assoc]
      _ = sectorProjector S α * (β • sectorProjector S β) := by rw [hPβ.1]
      _ = β • (sectorProjector S α * sectorProjector S β) := by rw [Matrix.mul_smul]
  exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- The sum of `sectorProjector S α` over all distinct eigenvalues `α` of `S` equals `1`. -/
theorem sum_sectorProjector_eq_one
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam) :
    ∑ α ∈ Finset.image lam Finset.univ, sectorProjector S α = 1 := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  simp_rw [sectorProjector_eq_unitary_conj_diagonal hdiag]
  rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hDsum : ∑ α ∈ Finset.image lam Finset.univ,
      Matrix.diagonal (fun i ↦ if lam i = α then (1 : ℂ) else 0) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]; rw [Finset.sum_ite_eq]; simp
    · simp [hij]
  rw [hDsum, Matrix.mul_one, hU2]

/-- Left multiplication by `sectorProjector S α` acts as the identity on `sectorSubmodule S α β`. -/
theorem sectorProjector_mul_of_mem_sectorSubmodule
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) {α β : ℂ}
    {X : Matrix n n ℂ} (hX : X ∈ sectorSubmodule S α β) :
    sectorProjector S α * X = X := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS
  have hleft : (∑ γ ∈ Finset.image lam Finset.univ, sectorProjector S γ) * X = X := by
    rw [sum_sectorProjector_eq_one hdiag, Matrix.one_mul]
  rw [Finset.sum_mul] at hleft
  have hvanish : ∀ γ ∈ Finset.image lam Finset.univ, γ ≠ α → sectorProjector S γ * X = 0 := by
    intro γ _ hne
    have hPγ := sectorProjector_mem_sectorSubmodule hS γ
    have h1 : γ • (sectorProjector S γ * X) = α • (sectorProjector S γ * X) := by
      calc
        γ • (sectorProjector S γ * X) = (γ • sectorProjector S γ) * X := by rw [Matrix.smul_mul]
        _ = (sectorProjector S γ * S) * X := by rw [hPγ.2]
        _ = sectorProjector S γ * (S * X) := by rw [Matrix.mul_assoc]
        _ = sectorProjector S γ * (α • X) := by rw [hX.1]
        _ = α • (sectorProjector S γ * X) := by rw [Matrix.mul_smul]
    exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  by_cases hα : α ∈ Finset.image lam Finset.univ
  · rwa [Finset.sum_eq_single_of_mem α hα hvanish] at hleft
  · have hX0 : X = 0 := by
      rw [← hleft]; exact Finset.sum_eq_zero fun γ hγ ↦ hvanish γ hγ (fun h ↦ hα (h ▸ hγ))
    simp [hX0]

/-- Right multiplication by `sectorProjector S β` acts as the identity on
`sectorSubmodule S α β`. -/
theorem mul_sectorProjector_of_mem_sectorSubmodule
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) {α β : ℂ}
    {X : Matrix n n ℂ} (hX : X ∈ sectorSubmodule S α β) :
    X * sectorProjector S β = X := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS
  have hright : X * (∑ γ ∈ Finset.image lam Finset.univ, sectorProjector S γ) = X := by
    rw [sum_sectorProjector_eq_one hdiag, Matrix.mul_one]
  rw [Matrix.mul_sum] at hright
  have hvanish : ∀ γ ∈ Finset.image lam Finset.univ, γ ≠ β → X * sectorProjector S γ = 0 := by
    intro γ _ hne
    have hPγ := sectorProjector_mem_sectorSubmodule hS γ
    have h1 : β • (X * sectorProjector S γ) = γ • (X * sectorProjector S γ) := by
      calc
        β • (X * sectorProjector S γ) = (β • X) * sectorProjector S γ := by rw [Matrix.smul_mul]
        _ = (X * S) * sectorProjector S γ := by rw [hX.2]
        _ = X * (S * sectorProjector S γ) := by rw [Matrix.mul_assoc]
        _ = X * (γ • sectorProjector S γ) := by rw [hPγ.1]
        _ = γ • (X * sectorProjector S γ) := by rw [Matrix.mul_smul]
    exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left (sub_ne_zero.mpr hne)
  by_cases hβ : β ∈ Finset.image lam Finset.univ
  · rwa [Finset.sum_eq_single_of_mem β hβ hvanish] at hright
  · have hX0 : X = 0 := by
      rw [← hright]; exact Finset.sum_eq_zero fun γ hγ ↦ hvanish γ hγ (fun h ↦ hβ (h ▸ hγ))
    simp [hX0]

/-- Canonical characterization of `sectorProjector S α`: it is the unique element in
`sectorSubmodule S α α` acting as two-sided identity on `sectorSubmodule S α α`. -/
theorem eq_sectorProjector_of_characterization
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ)) {α : ℂ} {P : Matrix n n ℂ}
    (hP_mem : P ∈ sectorSubmodule S α α)
    (hP_act : ∀ X ∈ sectorSubmodule S α α, P * X = X ∧ X * P = X) :
    P = sectorProjector S α :=
  (mul_sectorProjector_of_mem_sectorSubmodule hS hP_mem).symm.trans
    (hP_act _ (sectorProjector_mem_sectorSubmodule hS α)).1

/-- **Direct-sum decomposition into symmetry sectors**: every matrix `X : Matrix n n ℂ` decomposes
uniquely into components `sectorProjector S α * X * sectorProjector S β ∈ sectorSubmodule S α β`
indexed by pairs of eigenvalues `(α, β)` of `S`. -/
theorem directSum_sectorSubmodule
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ))
    {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (X : Matrix n n ℂ) :
    (∀ α β, sectorProjector S α * X * sectorProjector S β ∈ sectorSubmodule S α β) ∧
      X = ∑ α ∈ Finset.image lam Finset.univ, ∑ β ∈ Finset.image lam Finset.univ,
        sectorProjector S α * X * sectorProjector S β ∧
      ∀ Y : ℂ → ℂ → Matrix n n ℂ,
        (∀ α β, Y α β ∈ sectorSubmodule S α β) →
        X = ∑ α ∈ Finset.image lam Finset.univ, ∑ β ∈ Finset.image lam Finset.univ, Y α β →
        ∀ α ∈ Finset.image lam Finset.univ, ∀ β ∈ Finset.image lam Finset.univ,
          Y α β = sectorProjector S α * X * sectorProjector S β := by
  let Λ : Finset ℂ := Finset.image lam Finset.univ
  have hmem : ∀ α β, sectorProjector S α * X * sectorProjector S β ∈ sectorSubmodule S α β := by
    intro α β
    have hPα := sectorProjector_mem_sectorSubmodule hS α
    have hPβ := sectorProjector_mem_sectorSubmodule hS β
    exact ⟨by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPα.1, Matrix.smul_mul, Matrix.smul_mul],
      by rw [Matrix.mul_assoc, hPβ.2, Matrix.mul_smul]⟩
  have hdecomp : X = ∑ α ∈ Λ, ∑ β ∈ Λ, sectorProjector S α * X * sectorProjector S β := by
    calc
      X = (∑ α ∈ Λ, sectorProjector S α) * X * (∑ β ∈ Λ, sectorProjector S β) := by
        rw [sum_sectorProjector_eq_one hdiag, Matrix.one_mul, Matrix.mul_one]
      _ = ∑ α ∈ Λ, ∑ β ∈ Λ, sectorProjector S α * X * sectorProjector S β := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun α _ ↦
          Matrix.mul_sum Λ (fun β ↦ sectorProjector S β) (sectorProjector S α * X)
  refine ⟨hmem, hdecomp, fun Y hY hXY α₀ hα₀ β₀ hβ₀ ↦ ?_⟩
  have hproj : sectorProjector S α₀ * X * sectorProjector S β₀ =
      ∑ α ∈ Λ, ∑ β ∈ Λ, sectorProjector S α₀ * Y α β * sectorProjector S β₀ := by
    rw [hXY, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Matrix.mul_sum, Finset.sum_mul]
  have houter : ∀ α ∈ Λ, α ≠ α₀ →
      (∑ β ∈ Λ, sectorProjector S α₀ * Y α β * sectorProjector S β₀) = 0 := by
    intro α _ hα
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    calc
      sectorProjector S α₀ * Y α β * sectorProjector S β₀ =
          sectorProjector S α₀ * (sectorProjector S α * Y α β) * sectorProjector S β₀ := by
        rw [sectorProjector_mul_of_mem_sectorSubmodule hS (hY α β)]
      _ = (sectorProjector S α₀ * sectorProjector S α) * Y α β * sectorProjector S β₀ := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [sectorProjector_mul_of_ne hS hα.symm, Matrix.zero_mul, Matrix.zero_mul]
  have hinner : ∀ β ∈ Λ, β ≠ β₀ →
      sectorProjector S α₀ * Y α₀ β * sectorProjector S β₀ = 0 := by
    intro β _ hβ
    calc
      sectorProjector S α₀ * Y α₀ β * sectorProjector S β₀ =
          sectorProjector S α₀ * (Y α₀ β * sectorProjector S β) * sectorProjector S β₀ := by
        rw [mul_sectorProjector_of_mem_sectorSubmodule hS (hY α₀ β)]
      _ = sectorProjector S α₀ * Y α₀ β * (sectorProjector S β * sectorProjector S β₀) := by
        simp only [Matrix.mul_assoc]
      _ = 0 := by rw [sectorProjector_mul_of_ne hS hβ, Matrix.mul_zero]
  rw [hproj, Finset.sum_eq_single_of_mem α₀ hα₀ houter, Finset.sum_eq_single_of_mem β₀ hβ₀ hinner,
    sectorProjector_mul_of_mem_sectorSubmodule hS (hY α₀ β₀),
    mul_sectorProjector_of_mem_sectorSubmodule hS (hY α₀ β₀)]

/-- **Footnote 3**: An operator `X` commutes with `S` (`X ∈ commutantSubalgebra S`) if and only if
`X` is a sum of block-diagonal components in `sectorSubmodule S α α` over eigenvalues `α` of `S`. -/
theorem mem_commutantSubalgebra_iff_sum_diag_sectors
    {S : Matrix n n ℂ} (hS : S ∈ unitary (Matrix n n ℂ))
    {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (X : Matrix n n ℂ) :
    X ∈ commutantSubalgebra S ↔
      ∃ Y : ℂ → Matrix n n ℂ,
        (∀ α, Y α ∈ sectorSubmodule S α α) ∧
        X = ∑ α ∈ Finset.image lam Finset.univ, Y α := by
  constructor
  · intro hX
    have hcomm : S * X = X * S := hX
    obtain ⟨hmem, hdecomp, _⟩ := directSum_sectorSubmodule hS hdiag X
    refine ⟨fun α ↦ sectorProjector S α * X * sectorProjector S α, fun α ↦ hmem α α, ?_⟩
    conv_lhs => rw [hdecomp]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hoff : ∀ β ∈ Finset.image lam Finset.univ, β ≠ α →
        sectorProjector S α * X * sectorProjector S β = 0 := by
      intro β _ hβα
      have hPα := sectorProjector_mem_sectorSubmodule hS α
      have hPβ := sectorProjector_mem_sectorSubmodule hS β
      have h1 : α • (sectorProjector S α * X * sectorProjector S β) =
          β • (sectorProjector S α * X * sectorProjector S β) := by
        calc
          α • (sectorProjector S α * X * sectorProjector S β) =
              (α • sectorProjector S α) * X * sectorProjector S β := by
            rw [Matrix.smul_mul, Matrix.smul_mul]
          _ = (sectorProjector S α * S) * X * sectorProjector S β := by rw [hPα.2]
          _ = sectorProjector S α * (S * X) * sectorProjector S β := by simp only [Matrix.mul_assoc]
          _ = sectorProjector S α * (X * S) * sectorProjector S β := by rw [hcomm]
          _ = sectorProjector S α * X * (S * sectorProjector S β) := by simp only [Matrix.mul_assoc]
          _ = sectorProjector S α * X * (β • sectorProjector S β) := by rw [hPβ.1]
          _ = β • (sectorProjector S α * X * sectorProjector S β) := by rw [Matrix.mul_smul]
      exact (smul_eq_zero.mp (by rw [sub_smul, h1, sub_self])).resolve_left
        (sub_ne_zero.mpr hβα.symm)
    exact Finset.sum_eq_single_of_mem α hα hoff
  · rintro ⟨Y, hY, rfl⟩
    rw [mem_commutantSubalgebra_iff, Commute, SemiconjBy, Matrix.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [(hY α).1, (hY α).2]

end SectorDecomposition

section BucaProsen

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- **Theorem 5 (Buča and Prosen, part 1)**: If `S` is a strong symmetry of `(H, L)`, then the
GKSL generator `lindbladian H L` maps each symmetry sector `sectorSubmodule S α β` into itself. -/
theorem lindbladian_mapsTo_sectorSubmodule [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) (α β : ℂ) :
    Set.MapsTo (lindbladian H L) (sectorSubmodule S α β) (sectorSubmodule S α β) := by
  intro X hX
  change X ∈ sectorSubmodule S α β at hX
  change lindbladian H L X ∈ sectorSubmodule S α β
  rw [mem_sectorSubmodule_iff] at hX ⊢
  rw [lindbladian_apply]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hS.commute_hamiltonian.eq, Matrix.mul_assoc, hX.1, ← Matrix.mul_assoc, hX.1,
      Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, smul_comm (-Complex.I) α, Matrix.mul_sum,
      smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hLm : S * L m = L m * S := hS.commute_lindblad m
    have hLmh : S * (L m)ᴴ = (L m)ᴴ * S := hS.commute_conjTranspose_lindblad m
    have ht1 : S * (L m * X * (L m)ᴴ) = α • (L m * X * (L m)ᴴ) := by
      calc
        S * (L m * X * (L m)ᴴ) = (S * L m) * X * (L m)ᴴ := by simp only [Matrix.mul_assoc]
        _ = L m * (S * X) * (L m)ᴴ := by rw [hLm]; simp only [Matrix.mul_assoc]
        _ = α • (L m * X * (L m)ᴴ) := by rw [hX.1, Matrix.mul_smul, Matrix.smul_mul]
    have ht2 : S * ((L m)ᴴ * L m * X) = α • ((L m)ᴴ * L m * X) := by
      calc
        S * ((L m)ᴴ * L m * X) = (S * (L m)ᴴ) * L m * X := by simp only [Matrix.mul_assoc]
        _ = (L m)ᴴ * (S * L m) * X := by rw [hLmh]; simp only [Matrix.mul_assoc]
        _ = (L m)ᴴ * L m * (S * X) := by rw [hLm]; simp only [Matrix.mul_assoc]
        _ = α • ((L m)ᴴ * L m * X) := by rw [hX.1, Matrix.mul_smul]
    have ht3 : S * (X * ((L m)ᴴ * L m)) = α • (X * ((L m)ᴴ * L m)) := by
      rw [← Matrix.mul_assoc, hX.1, Matrix.smul_mul]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, ht1, ht2, ht3, ← smul_add,
      smul_comm ((1 : ℂ) / 2) α, ← smul_sub]
  · rw [Matrix.add_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.mul_assoc H X S, hX.2,
      Matrix.mul_smul, Matrix.mul_assoc X H S, ← hS.commute_hamiltonian.eq,
      ← Matrix.mul_assoc X S H, hX.2, Matrix.smul_mul, ← smul_sub, smul_comm (-Complex.I) β,
      Finset.sum_mul, smul_add, Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hLm : S * L m = L m * S := hS.commute_lindblad m
    have hLmh : S * (L m)ᴴ = (L m)ᴴ * S := hS.commute_conjTranspose_lindblad m
    have ht1 : L m * X * (L m)ᴴ * S = β • (L m * X * (L m)ᴴ) := by
      calc
        L m * X * (L m)ᴴ * S = L m * X * ((L m)ᴴ * S) := by simp only [Matrix.mul_assoc]
        _ = L m * (X * S) * (L m)ᴴ := by rw [← hLmh]; simp only [Matrix.mul_assoc]
        _ = β • (L m * X * (L m)ᴴ) := by rw [hX.2, Matrix.mul_smul, Matrix.smul_mul]
    have ht2 : (L m)ᴴ * L m * X * S = β • ((L m)ᴴ * L m * X) := by
      rw [Matrix.mul_assoc, hX.2, Matrix.mul_smul]
    have ht3 : X * ((L m)ᴴ * L m) * S = β • (X * ((L m)ᴴ * L m)) := by
      calc
        X * ((L m)ᴴ * L m) * S = X * (L m)ᴴ * (L m * S) := by simp only [Matrix.mul_assoc]
        _ = X * ((L m)ᴴ * S) * L m := by rw [← hLm]; simp only [Matrix.mul_assoc]
        _ = (X * S) * ((L m)ᴴ * L m) := by rw [← hLmh]; simp only [Matrix.mul_assoc]
        _ = β • (X * ((L m)ᴴ * L m)) := by rw [hX.2, Matrix.smul_mul]
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, ht1, ht2, ht3, ← smul_add,
      smul_comm ((1 : ℂ) / 2) β, ← smul_sub]

/-- Restriction of a matrix `X : Matrix n n ℂ` to the `α`-eigenspace index type
`{i : n // lam i = α}` in the unitary eigenbasis `U`. -/
noncomputable def sectorRestrict (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ where
  toFun X := ((U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)).submatrix Subtype.val Subtype.val
  map_add' X Y := by ext i j; simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by ext i j; simp

/-- Zero-padding of an `α`-sector matrix `A` to `n × n`. -/
noncomputable def padBlock (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j ↦ if hi : lam i = α then if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma padBlock_apply (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) (i j : n) :
    padBlock lam α A i j =
      if hi : lam i = α then if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0 :=
  rfl

omit [Fintype n] [DecidableEq n] in
@[simp]
lemma padBlock_submatrix (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    (padBlock lam α A).submatrix Subtype.val Subtype.val = A := by
  ext i j; simp [padBlock_apply, i.2, j.2]

omit [DecidableEq n] in
private lemma sum_eq_sum_subtype_of_eq_zero (p : n → Prop) [DecidablePred p] (f : n → ℂ)
    (hf : ∀ i : n, ¬ p i → f i = 0) :
    ∑ i : n, f i = ∑ x : Subtype p, f x.1 := by
  have h1 : ∑ i : n, f i = ∑ i ∈ Finset.univ.filter p, f i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h : p i
    · simp [h]
    · simp [h, hf i h]
  have hmap : Finset.univ.map (Function.Embedding.subtype p) = Finset.univ.filter p := by
    ext i; simp
  rw [h1, ← hmap, Finset.sum_map]
  rfl

omit [DecidableEq n] in
private lemma sum_dite_subtype (p : n → Prop) [DecidablePred p] (g : Subtype p → ℂ) :
    (∑ i : n, if h : p i then g ⟨i, h⟩ else 0) = ∑ x : Subtype p, g x := by
  rw [sum_eq_sum_subtype_of_eq_zero p _ (fun i hi ↦ by simp [hi])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [x.2]

/-- Zero-padded embedding of an `α`-sector matrix `A` back into `Matrix n n ℂ` via the unitary
eigenbasis `U`. -/
noncomputable def sectorEmbed (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ) :
    Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := (U : Matrix n n ℂ) * padBlock lam α A * (U : Matrix n n ℂ)ᴴ
  map_add' A B := by
    have hpad : padBlock lam α (A + B) = padBlock lam α A + padBlock lam α B := by
      ext i j; simp only [padBlock_apply, Matrix.add_apply]; split_ifs <;> simp
    rw [hpad, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by
    have hpad : padBlock lam α (c • A) = c • padBlock lam α A := by
      ext i j; simp only [padBlock_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    rw [RingHom.id_apply, hpad, Matrix.mul_smul, Matrix.smul_mul]

lemma sectorEmbed_apply (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    sectorEmbed U lam α A = (U : Matrix n n ℂ) * padBlock lam α A * (U : Matrix n n ℂ)ᴴ :=
  rfl

private lemma entry_eq_zero_of_commute_diagonal {lam : n → ℂ} {M : Matrix n n ℂ}
    (hM : Commute (Matrix.diagonal lam) M) {i j : n} (hne : lam i ≠ lam j) :
    M i j = 0 := by
  have h1 := congr_fun (congr_fun hM.eq i) j
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_ite_eq'] at h1
  exact (mul_eq_zero.mp (by linear_combination h1 : (lam i - lam j) * M i j = 0)).resolve_left
    (sub_ne_zero.mpr hne)

private lemma commute_diagonal_conj_of_mem_commutant
    {S X : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hX : X ∈ commutantSubalgebra S) :
    Commute (Matrix.diagonal lam) ((U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ)) := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  rw [Commute, SemiconjBy, ← hdiag]
  calc
    U_matᴴ * S * U_mat * (U_matᴴ * X * U_mat) = U_matᴴ * S * (U_mat * U_matᴴ) * X * U_mat := by
      simp only [Matrix.mul_assoc]
    _ = U_matᴴ * (S * X) * U_mat := by rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U_matᴴ * (X * S) * U_mat := by rw [hX.eq]
    _ = U_matᴴ * X * (U_mat * U_matᴴ) * S * U_mat := by
      rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = U_matᴴ * X * U_mat * (U_matᴴ * S * U_mat) := by simp only [Matrix.mul_assoc]

/-- On `commutantSubalgebra S`, `sectorRestrict U lam α` is multiplicative. -/
theorem sectorRestrict_mul_of_mem_commutant
    {S X Y : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hX : X ∈ commutantSubalgebra S) (α : ℂ) :
    sectorRestrict U lam α (X * Y) = sectorRestrict U lam α X * sectorRestrict U lam α Y := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  have hcommX := commute_diagonal_conj_of_mem_commutant hdiag hX
  ext i k
  have hconj : U_matᴴ * (X * Y) * U_mat = (U_matᴴ * X * U_mat) * (U_matᴴ * Y * U_mat) := by
    calc
      U_matᴴ * (X * Y) * U_mat = U_matᴴ * X * (U_mat * U_matᴴ) * Y * U_mat := by
        rw [hU2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (U_matᴴ * X * U_mat) * (U_matᴴ * Y * U_mat) := by simp only [Matrix.mul_assoc]
  have hentry : (U_matᴴ * (X * Y) * U_mat) i.1 k.1 =
      ((U_matᴴ * X * U_mat) * (U_matᴴ * Y * U_mat)) i.1 k.1 :=
    congr_fun (congr_fun hconj i.1) k.1
  change (U_matᴴ * (X * Y) * U_mat) i.1 k.1 =
    ∑ j : {j : n // lam j = α}, (U_matᴴ * X * U_mat) i.1 j.1 * (U_matᴴ * Y * U_mat) j.1 k.1
  rw [hentry, Matrix.mul_apply]
  refine sum_eq_sum_subtype_of_eq_zero (fun j ↦ lam j = α) _ fun j hj ↦ ?_
  have h0 : (U_matᴴ * X * U_mat) i.1 j = 0 :=
    entry_eq_zero_of_commute_diagonal hcommX (by rw [i.2]; exact fun h ↦ hj h.symm)
  simp [h0]

/-- `sectorEmbed U lam α A` always lies in `sectorSubmodule S α α` (and hence in
`commutantSubalgebra S`). -/
theorem sectorEmbed_mem_sectorSubmodule
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (α : ℂ) (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    sectorEmbed U lam α A ∈ sectorSubmodule S α α := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hSU : S * U_mat = U_mat * Matrix.diagonal lam := (unitary_conj_diagonal_symm hdiag).1
  have hUS : U_matᴴ * S = Matrix.diagonal lam * U_matᴴ := (unitary_conj_diagonal_symm hdiag).2
  have hdiag_P : Matrix.diagonal lam * padBlock lam α A = α • padBlock lam α A := by
    ext i j; simp only [padBlock_apply, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi hj <;> simp [hi]
  have hP_diag : padBlock lam α A * Matrix.diagonal lam = α • padBlock lam α A := by
    ext i j; simp only [padBlock_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
    split_ifs with hi hj <;> simp [*, mul_comm]
  rw [mem_sectorSubmodule_iff, sectorEmbed_apply]
  refine ⟨?_, ?_⟩
  · calc
      S * (U_mat * padBlock lam α A * U_matᴴ) = (S * U_mat) * padBlock lam α A * U_matᴴ := by
        simp only [Matrix.mul_assoc]
      _ = U_mat * (Matrix.diagonal lam * padBlock lam α A) * U_matᴴ := by
        rw [hSU]; simp only [Matrix.mul_assoc]
      _ = α • (U_mat * padBlock lam α A * U_matᴴ) := by
        rw [hdiag_P, Matrix.mul_smul, Matrix.smul_mul]
  · calc
      U_mat * padBlock lam α A * U_matᴴ * S = U_mat * padBlock lam α A * (U_matᴴ * S) := by
        simp only [Matrix.mul_assoc]
      _ = U_mat * (padBlock lam α A * Matrix.diagonal lam) * U_matᴴ := by
        rw [hUS]; simp only [Matrix.mul_assoc]
      _ = α • (U_mat * padBlock lam α A * U_matᴴ) := by
        rw [hP_diag, Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem sectorRestrict_sectorEmbed
    (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    sectorRestrict U lam α (sectorEmbed U lam α A) = A := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU1 : U_matᴴ * U_mat = 1 := Unitary.coe_star_mul_self U
  have hconj : U_matᴴ * sectorEmbed U lam α A * U_mat = padBlock lam α A := by
    rw [sectorEmbed_apply]
    calc
      U_matᴴ * (U_mat * padBlock lam α A * U_matᴴ) * U_mat =
          (U_matᴴ * U_mat) * padBlock lam α A * (U_matᴴ * U_mat) := by
        simp only [Matrix.mul_assoc]
      _ = padBlock lam α A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  change (U_matᴴ * sectorEmbed U lam α A * U_mat).submatrix Subtype.val Subtype.val = A
  rw [hconj, padBlock_submatrix]

theorem sectorEmbed_sectorRestrict
    {S ρ : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    {α : ℂ} (hρ : ρ ∈ sectorSubmodule S α α) :
    sectorEmbed U lam α (sectorRestrict U lam α ρ) = ρ := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
  have hSU : S * U_mat = U_mat * Matrix.diagonal lam := (unitary_conj_diagonal_symm hdiag).1
  have hUS : U_matᴴ * S = Matrix.diagonal lam * U_matᴴ := (unitary_conj_diagonal_symm hdiag).2
  let ρ' : Matrix n n ℂ := U_matᴴ * ρ * U_mat
  have hdiag_l : Matrix.diagonal lam * ρ' = α • ρ' := by
    calc
      Matrix.diagonal lam * ρ' = (Matrix.diagonal lam * U_matᴴ) * ρ * U_mat := by
        simp only [ρ', Matrix.mul_assoc]
      _ = U_matᴴ * (S * ρ) * U_mat := by rw [← hUS]; simp only [Matrix.mul_assoc]
      _ = α • ρ' := by rw [hρ.1, Matrix.mul_smul, Matrix.smul_mul]
  have hdiag_r : ρ' * Matrix.diagonal lam = α • ρ' := by
    calc
      ρ' * Matrix.diagonal lam = U_matᴴ * ρ * (U_mat * Matrix.diagonal lam) := by
        simp only [ρ', Matrix.mul_assoc]
      _ = U_matᴴ * (ρ * S) * U_mat := by rw [← hSU]; simp only [Matrix.mul_assoc]
      _ = α • ρ' := by rw [hρ.2, Matrix.mul_smul, Matrix.smul_mul]
  have hpad : padBlock lam α (sectorRestrict U lam α ρ) = ρ' := by
    ext a b
    simp only [padBlock_apply, sectorRestrict, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.submatrix_apply]
    split_ifs with ha hb
    · rfl
    · have h1 := congr_fun (congr_fun hdiag_r a) b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at h1
      exact ((mul_eq_zero.mp (by linear_combination h1 : (lam b - α) * ρ' a b = 0)).resolve_left
        (sub_ne_zero.mpr hb)).symm
    · have h1 := congr_fun (congr_fun hdiag_l a) b
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul] at h1
      exact ((mul_eq_zero.mp (by linear_combination h1 : (lam a - α) * ρ' a b = 0)).resolve_left
        (sub_ne_zero.mpr ha)).symm
  rw [sectorEmbed_apply, hpad]
  calc
    U_mat * ρ' * U_matᴴ = (U_mat * U_matᴴ) * ρ * (U_mat * U_matᴴ) := by
      simp only [ρ', Matrix.mul_assoc]
    _ = ρ := by rw [hU2, Matrix.one_mul, Matrix.mul_one]

private lemma mul_sectorEmbed_of_mem_commutant
    {S X : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hX : X ∈ commutantSubalgebra S) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    X * sectorEmbed U lam α A = sectorEmbed U lam α (sectorRestrict U lam α X * A) := by
  have hA := sectorEmbed_mem_sectorSubmodule hdiag α A
  have hprod : X * sectorEmbed U lam α A ∈ sectorSubmodule S α α :=
    ⟨by rw [← Matrix.mul_assoc, hX.eq, Matrix.mul_assoc, hA.1, Matrix.mul_smul],
     by rw [Matrix.mul_assoc, hA.2, Matrix.mul_smul]⟩
  rw [← sectorEmbed_sectorRestrict hdiag hprod, sectorRestrict_mul_of_mem_commutant hdiag hX,
    sectorRestrict_sectorEmbed]

private lemma sectorEmbed_mul_of_mem_commutant
    {S X : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hX : X ∈ commutantSubalgebra S) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    sectorEmbed U lam α A * X = sectorEmbed U lam α (A * sectorRestrict U lam α X) := by
  have hA := sectorEmbed_mem_sectorSubmodule hdiag α A
  have hEA_comm : sectorEmbed U lam α A ∈ commutantSubalgebra S := hA.1.trans hA.2.symm
  have hprod : sectorEmbed U lam α A * X ∈ sectorSubmodule S α α :=
    ⟨by rw [← Matrix.mul_assoc, hA.1, Matrix.smul_mul],
     by rw [Matrix.mul_assoc, ← hX.eq, ← Matrix.mul_assoc, hA.2, Matrix.smul_mul]⟩
  rw [← sectorEmbed_sectorRestrict hdiag hprod, sectorRestrict_mul_of_mem_commutant hdiag hEA_comm,
    sectorRestrict_sectorEmbed]

private lemma sectorRestrict_conjTranspose
    (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ) (X : Matrix n n ℂ) :
    sectorRestrict U lam α Xᴴ = (sectorRestrict U lam α X)ᴴ := by
  have hconj : ((U : Matrix n n ℂ)ᴴ * X * (U : Matrix n n ℂ))ᴴ =
      (U : Matrix n n ℂ)ᴴ * Xᴴ * (U : Matrix n n ℂ) := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  ext i j
  simp only [sectorRestrict, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_apply,
    Matrix.submatrix_apply, ← hconj]

/-- Intertwining between the full GKSL generator `lindbladian H L` and the `α`-sector GKSL
generator under `sectorEmbed`. -/
theorem lindbladian_sectorEmbed [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (α : ℂ) (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    lindbladian H L (sectorEmbed U lam α A) =
      sectorEmbed U lam α
        (lindbladian (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m)) A) := by
  let Lα := fun m ↦ sectorRestrict U lam α (L m)
  have hH : H ∈ commutantSubalgebra S := hS.commute_hamiltonian
  have hL : ∀ m, L m ∈ commutantSubalgebra S := hS.commute_lindblad
  have hLh : ∀ m, (L m)ᴴ ∈ commutantSubalgebra S := hS.commute_conjTranspose_lindblad
  have hLh_eq : ∀ m, sectorRestrict U lam α (L m)ᴴ = (Lα m)ᴴ :=
    fun m ↦ sectorRestrict_conjTranspose U lam α (L m)
  rw [lindbladian_apply, lindbladian_apply, map_add, map_smul, map_sub,
    mul_sectorEmbed_of_mem_commutant hdiag hH, sectorEmbed_mul_of_mem_commutant hdiag hH, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hL_prod : (L m)ᴴ * L m ∈ commutantSubalgebra S := (hLh m).mul_right (hL m)
  have hL_prod_res : sectorRestrict U lam α ((L m)ᴴ * L m) = (Lα m)ᴴ * Lα m := by
    rw [sectorRestrict_mul_of_mem_commutant hdiag (hLh m), hLh_eq m]
  rw [map_sub, map_smul, map_add,
    mul_sectorEmbed_of_mem_commutant hdiag (hL m),
    sectorEmbed_mul_of_mem_commutant hdiag (hLh m), hLh_eq m,
    mul_sectorEmbed_of_mem_commutant hdiag hL_prod,
    sectorEmbed_mul_of_mem_commutant hdiag hL_prod, hL_prod_res]

private lemma trace_sectorEmbed
    (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    (sectorEmbed U lam α A).trace = A.trace := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU1 : U_matᴴ * U_mat = 1 := Unitary.coe_star_mul_self U
  rw [sectorEmbed_apply]
  calc
    (U_mat * padBlock lam α A * U_matᴴ).trace = (U_matᴴ * (U_mat * padBlock lam α A)).trace :=
      Matrix.trace_mul_comm _ _
    _ = ((U_matᴴ * U_mat) * padBlock lam α A).trace := by rw [Matrix.mul_assoc]
    _ = (padBlock lam α A).trace := by rw [hU1, Matrix.one_mul]
    _ = ∑ i : n, (if hi : lam i = α then A ⟨i, hi⟩ ⟨i, hi⟩ else 0) := by
      simp only [Matrix.trace, Matrix.diag, padBlock_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> rfl
    _ = A.trace := sum_dite_subtype (fun i ↦ lam i = α) (fun x ↦ A x x)

omit [DecidableEq n] in
private lemma quad_padBlock (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) (v : n → ℂ) :
    star v ⬝ᵥ (padBlock lam α A *ᵥ v) =
      star (fun i : {i : n // lam i = α} ↦ v i.1) ⬝ᵥ
        (A *ᵥ fun i : {i : n // lam i = α} ↦ v i.1) := by
  simp only [dotProduct, Matrix.mulVec, padBlock_apply]
  have hinner : ∀ i : n,
      star (v i) * ∑ j : n,
        (if hi : lam i = α then if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) * v j =
      if hi : lam i = α then
        star (v i) * ∑ y : {j : n // lam j = α}, A ⟨i, hi⟩ y * v y.1
      else 0 := by
    intro i
    split_ifs with hi
    · congr 1
      have hterm : (∑ j : n, (if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ else 0) * v j) =
          ∑ j : n, if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ * v j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
      rw [hterm, sum_dite_subtype (fun j ↦ lam j = α) (fun y ↦ A ⟨i, hi⟩ y * v y.1)]
    · rw [Finset.sum_eq_zero (fun j _ ↦ zero_mul _), mul_zero]
  calc
    ∑ i : n, star (v i) * ∑ j : n,
        (if hi : lam i = α then if hj : lam j = α then A ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0) * v j =
        ∑ i : n, if hi : lam i = α then
          star (v i) * ∑ y : {j : n // lam j = α}, A ⟨i, hi⟩ y * v y.1
        else 0 := Finset.sum_congr rfl fun i _ ↦ hinner i
    _ = ∑ x : {i : n // lam i = α},
          star (v x.1) * ∑ y : {j : n // lam j = α}, A x y * v y.1 :=
      sum_dite_subtype (fun i ↦ lam i = α)
        (fun x ↦ star (v x.1) * ∑ y : {j : n // lam j = α}, A x y * v y.1)

private lemma posSemidef_sectorEmbed_iff
    (U : unitary (Matrix n n ℂ)) (lam : n → ℂ) (α : ℂ)
    (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    (sectorEmbed U lam α A).PosSemidef ↔ A.PosSemidef := by
  let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
  have hU1 : U_matᴴ * U_mat = 1 := Unitary.coe_star_mul_self U
  constructor
  · intro hEA
    have hPA : (padBlock lam α A).PosSemidef := by
      have hconj : U_matᴴ * sectorEmbed U lam α A * U_mat = padBlock lam α A := by
        rw [sectorEmbed_apply]
        calc
          U_matᴴ * (U_mat * padBlock lam α A * U_matᴴ) * U_mat =
              (U_matᴴ * U_mat) * padBlock lam α A * (U_matᴴ * U_mat) := by
            simp only [Matrix.mul_assoc]
          _ = padBlock lam α A := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
      rw [← hconj]
      exact hEA.conjTranspose_mul_mul_same U_mat
    have hsub : ((padBlock lam α A).submatrix
        (Subtype.val : {i : n // lam i = α} → n) Subtype.val).PosSemidef :=
      hPA.submatrix (Subtype.val : {i : n // lam i = α} → n)
    rwa [padBlock_submatrix] at hsub
  · intro hA
    have hPA : (padBlock lam α A).PosSemidef := by
      have hPA_herm : (padBlock lam α A).IsHermitian := by
        ext i j; simp only [padBlock_apply, Matrix.conjTranspose_apply]
        by_cases hj : lam j = α
        · by_cases hi : lam i = α
          · simp only [hj, hi, ↓reduceDIte]; exact hA.isHermitian.apply ⟨i, hi⟩ ⟨j, hj⟩
          · simp [hj, hi]
        · by_cases hi : lam i = α <;> simp [hj, hi]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hPA_herm fun v ↦ ?_
      rw [quad_padBlock]
      exact hA.dotProduct_mulVec_nonneg _
    rw [sectorEmbed_apply]
    exact hPA.mul_mul_conjTranspose_same U_mat

/-- `sectorEmbed U lam α A` is a NESS of `(H, L)` if and only if `A` is a NESS of the restricted
sector dynamics `(sectorRestrict U lam α H, fun m ↦ sectorRestrict U lam α (L m))`. -/
theorem isNESS_sectorEmbed_iff [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (α : ℂ) (A : Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) :
    IsNESS H L (sectorEmbed U lam α A) ↔
      IsNESS (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m)) A := by
  simp only [isNESS_iff, isDensityMatrix_iff, posSemidef_sectorEmbed_iff, trace_sectorEmbed,
    lindbladian_sectorEmbed hS hdiag]
  refine and_congr_right fun _ ↦ ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, map_zero]⟩
  have h1 := congr_arg (sectorRestrict U lam α) h0
  rwa [sectorRestrict_sectorEmbed, map_zero] at h1

private lemma nonempty_sector_and_isHermitian
    {S H : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hH : H.IsHermitian) {α : ℂ} (hα : α ∈ spectrum ℂ S) :
    Nonempty {i : n // lam i = α} ∧ (sectorRestrict U lam α H).IsHermitian := by
  obtain ⟨i₀, hi₀⟩ : α ∈ Set.range lam := by rwa [← spectrum_eq_range_eigenvalues hdiag]
  refine ⟨⟨⟨i₀, hi₀⟩⟩, ?_⟩
  change (sectorRestrict U lam α H)ᴴ = sectorRestrict U lam α H
  rw [← sectorRestrict_conjTranspose, hH.eq]

/-- **Theorem 5 (Buča and Prosen, part 2)**: When `S` is a strong symmetry of `(H, L)` with `H`
Hermitian, every symmetry sector `sectorSubmodule S α α` (`α ∈ spectrum ℂ S`) contains at least
one NESS. -/
theorem exists_isNESS_mem_sectorSubmodule [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) (hH : H.IsHermitian)
    {α : ℂ} (hα : α ∈ spectrum ℂ S) :
    ∃ ρ : Matrix n n ℂ, IsNESS H L ρ ∧ ρ ∈ sectorSubmodule S α α := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS.mem_unitary
  obtain ⟨hnonempty, hHα⟩ := nonempty_sector_and_isHermitian hdiag hH hα
  have := hnonempty
  obtain ⟨A, hA_ness⟩ := exists_isNESS hHα (fun m ↦ sectorRestrict U lam α (L m))
  refine ⟨sectorEmbed U lam α A, (isNESS_sectorEmbed_iff hS hdiag α A).mpr hA_ness,
    sectorEmbed_mem_sectorSubmodule hdiag α A⟩

end BucaProsen

section SectorUniqueness

variable {n ι : Type*} [Fintype n] [DecidableEq n]

/-- If `𝒢` generates `commutantSubalgebra S`, then its block restriction generates the full
matrix algebra on `{i : n // lam i = α}`. -/
theorem adjoin_sectorRestrict_eq_top_of_eq_commutantSubalgebra
    {S : Matrix n n ℂ} {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    {𝒢 : Set (Matrix n n ℂ)} (hgen : Algebra.adjoin ℂ 𝒢 = commutantSubalgebra S) (α : ℂ) :
    Algebra.adjoin ℂ (sectorRestrict U lam α '' 𝒢) = ⊤ := by
  rw [eq_top_iff]
  intro A _
  let X : Matrix n n ℂ := sectorEmbed U lam α A
  have hX_comm : X ∈ commutantSubalgebra S := by
    have hX_sec := sectorEmbed_mem_sectorSubmodule hdiag α A
    exact hX_sec.1.trans hX_sec.2.symm
  have hX_adj : X ∈ Algebra.adjoin ℂ 𝒢 := hgen ▸ hX_comm
  suffices hmap : ∀ Y ∈ Algebra.adjoin ℂ 𝒢,
      sectorRestrict U lam α Y ∈ Algebra.adjoin ℂ (sectorRestrict U lam α '' 𝒢) by
    simpa [X] using hmap X hX_adj
  intro Y hY
  induction hY using Algebra.adjoin_induction with
  | mem G hG => exact Algebra.subset_adjoin ⟨G, hG, rfl⟩
  | algebraMap c =>
    have halg : sectorRestrict U lam α (algebraMap ℂ (Matrix n n ℂ) c) =
        algebraMap ℂ (Matrix {i : n // lam i = α} {i : n // lam i = α} ℂ) c := by
      have hc : algebraMap ℂ (Matrix n n ℂ) c = c • (1 : Matrix n n ℂ) := by
        ext a b; simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
      have hU1 : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
      rw [hc, map_smul]
      ext i j
      simp only [sectorRestrict, LinearMap.coe_mk, AddHom.coe_mk, Matrix.smul_apply,
        Matrix.submatrix_apply, Matrix.mul_one, hU1, Matrix.one_apply,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply, Subtype.coe_inj, smul_eq_mul]
      split_ifs <;> simp
    rw [halg]
    exact Subalgebra.algebraMap_mem _ _
  | add Y₁ Y₂ _ _ ih₁ ih₂ => rw [map_add]; exact add_mem ih₁ ih₂
  | mul Y₁ Y₂ hY₁ _ ih₁ ih₂ =>
    rw [sectorRestrict_mul_of_mem_commutant hdiag (hgen ▸ hY₁)]
    exact mul_mem ih₁ ih₂

private lemma adjoin_sectorRestrict_effectiveHamiltonian [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    (hgen : Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) =
      commutantSubalgebra S) (α : ℂ) :
    Algebra.adjoin ℂ
      (insert (sectorRestrict U lam α H - (Complex.I / 2) •
        ∑ m, (sectorRestrict U lam α (L m))ᴴ * sectorRestrict U lam α (L m))
        (Set.range fun m ↦ sectorRestrict U lam α (L m))) = ⊤ := by
  have himg : sectorRestrict U lam α ''
      insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L) =
      insert (sectorRestrict U lam α H - (Complex.I / 2) •
        ∑ m, (sectorRestrict U lam α (L m))ᴴ * sectorRestrict U lam α (L m))
        (Set.range fun m ↦ sectorRestrict U lam α (L m)) := by
    rw [Set.image_insert_eq, ← Set.range_comp]
    congr 1
    rw [map_sub, map_smul, map_sum]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [sectorRestrict_mul_of_mem_commutant hdiag (hS.commute_conjTranspose_lindblad m),
      sectorRestrict_conjTranspose]
  rw [← himg]
  exact adjoin_sectorRestrict_eq_top_of_eq_commutantSubalgebra hdiag hgen α

/-- **Corollary 6 (`cor:sym_1`, block positive definiteness)**: Under the hypotheses of Corollary 6,
for any unitary eigenbasis `U` of `S`, the `α`-sector restriction of any NESS in
`sectorSubmodule S α α` is positive definite. -/
theorem sectorRestrict_posDef_of_isNESS [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) (hH : H.IsHermitian)
    (hgen : Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) =
      commutantSubalgebra S)
    {U : unitary (Matrix n n ℂ)} {lam : n → ℂ}
    (hdiag : (U : Matrix n n ℂ)ᴴ * S * (U : Matrix n n ℂ) = Matrix.diagonal lam)
    {α : ℂ} (hα : α ∈ spectrum ℂ S)
    {ρ : Matrix n n ℂ} (hρ : IsNESS H L ρ) (hρ_sec : ρ ∈ sectorSubmodule S α α) :
    (sectorRestrict U lam α ρ).PosDef := by
  obtain ⟨hnonempty, hHα⟩ := nonempty_sector_and_isHermitian hdiag hH hα
  have := hnonempty
  have hgenα := adjoin_sectorRestrict_effectiveHamiltonian hS hdiag hgen α
  have hA_ness : IsNESS (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m))
      (sectorRestrict U lam α ρ) := by
    rw [← isNESS_sectorEmbed_iff hS hdiag, sectorEmbed_sectorRestrict hdiag hρ_sec]
    exact hρ
  exact (unique_isNESS_and_posDef hHα hgenα).1 hA_ness

/-- **Corollary 6 (`cor:sym_1`)**: If `S` is a strong symmetry of `(H, L)` with `H` Hermitian and
`{H - (i / 2) ∑_m L_m† L_m, L_m}` generates the entire commutant of `S`, then for every
eigenvalue `α ∈ spectrum ℂ S`, there is a unique NESS `ρ` in `sectorSubmodule S α α`, and `ρ` is
strictly positive on the `α`-eigenspace of `S`. -/
theorem unique_isNESS_in_sector_and_posDef [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) (hH : H.IsHermitian)
    (hgen : Algebra.adjoin ℂ
      (insert (H - (Complex.I / 2) • ∑ m, (L m)ᴴ * L m) (Set.range L)) =
      commutantSubalgebra S)
    {α : ℂ} (hα : α ∈ spectrum ℂ S) :
    (∃! ρ : Matrix n n ℂ, IsNESS H L ρ ∧ ρ ∈ sectorSubmodule S α α) ∧
      ∀ {ρ : Matrix n n ℂ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S α α →
        ∀ v : n → ℂ, v ≠ 0 → S *ᵥ v = α • v → 0 < RCLike.re (star v ⬝ᵥ ρ *ᵥ v) := by
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS.mem_unitary
  obtain ⟨hnonempty, hHα⟩ := nonempty_sector_and_isHermitian hdiag hH hα
  have := hnonempty
  obtain ⟨_, huniq_α⟩ :=
    unique_isNESS_and_posDef hHα (adjoin_sectorRestrict_effectiveHamiltonian hS hdiag hgen α)
  refine ⟨?_, ?_⟩
  · obtain ⟨ρ₀, hρ₀_ness, hρ₀_sec⟩ := exists_isNESS_mem_sectorSubmodule hS hH hα
    refine ⟨ρ₀, ⟨hρ₀_ness, hρ₀_sec⟩, fun ρ ⟨hρ_ness, hρ_sec⟩ ↦ ?_⟩
    have hA : IsNESS (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m))
        (sectorRestrict U lam α ρ) := by
      rw [← isNESS_sectorEmbed_iff hS hdiag, sectorEmbed_sectorRestrict hdiag hρ_sec]; exact hρ_ness
    have hA₀ : IsNESS (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m))
        (sectorRestrict U lam α ρ₀) := by
      rw [← isNESS_sectorEmbed_iff hS hdiag, sectorEmbed_sectorRestrict hdiag hρ₀_sec]
      exact hρ₀_ness
    calc
      ρ = sectorEmbed U lam α (sectorRestrict U lam α ρ) :=
        (sectorEmbed_sectorRestrict hdiag hρ_sec).symm
      _ = sectorEmbed U lam α (sectorRestrict U lam α ρ₀) := congr_arg _ (huniq_α hA hA₀)
      _ = ρ₀ := sectorEmbed_sectorRestrict hdiag hρ₀_sec
  · intro ρ hρ_ness hρ_sec v hv_ne hv_eig
    have hA_pd : (sectorRestrict U lam α ρ).PosDef :=
      sectorRestrict_posDef_of_isNESS hS hH hgen hdiag hα hρ_ness hρ_sec
    let U_mat : Matrix n n ℂ := (U : Matrix n n ℂ)
    have hU2 : U_mat * U_matᴴ = 1 := Unitary.coe_mul_star_self U
    let y : n → ℂ := U_matᴴ *ᵥ v
    have hy_ne : y ≠ 0 := fun hy0 ↦ hv_ne <| by
      calc
        v = (U_mat * U_matᴴ) *ᵥ v := by rw [hU2, Matrix.one_mulVec]
        _ = U_mat *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hy0, Matrix.mulVec_zero]
    have hy_supp : ∀ i : n, lam i ≠ α → y i = 0 := by
      intro i hi
      have h1 : Matrix.diagonal lam *ᵥ y = α • y := by
        calc
          Matrix.diagonal lam *ᵥ y = (U_matᴴ * S * U_mat) *ᵥ (U_matᴴ *ᵥ v) := by rw [hdiag]
          _ = (U_matᴴ * S * (U_mat * U_matᴴ)) *ᵥ v := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = U_matᴴ *ᵥ (S *ᵥ v) := by rw [hU2, Matrix.mul_one, Matrix.mulVec_mulVec]
          _ = α • y := by rw [hv_eig, Matrix.mulVec_smul]
      have h2 := congr_fun h1 i
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at h2
      exact (mul_eq_zero.mp (by linear_combination h2 : (lam i - α) * y i = 0)).resolve_left
        (sub_ne_zero.mpr hi)
    let w : {i : n // lam i = α} → ℂ := fun i ↦ y i.1
    have hw_ne : w ≠ 0 := fun hw0 ↦ hy_ne <| by
      ext i; by_cases hi : lam i = α
      · exact congr_fun hw0 ⟨i, hi⟩
      · exact hy_supp i hi
    have hquad : star v ⬝ᵥ (ρ *ᵥ v) = star w ⬝ᵥ (sectorRestrict U lam α ρ *ᵥ w) := by
      conv_lhs => rw [← sectorEmbed_sectorRestrict hdiag hρ_sec, sectorEmbed_apply]
      have hcalc : star v ⬝ᵥ ((U_mat * padBlock lam α (sectorRestrict U lam α ρ) * U_matᴴ) *ᵥ v) =
          star y ⬝ᵥ (padBlock lam α (sectorRestrict U lam α ρ) *ᵥ y) := by
        simp only [y, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          Matrix.conjTranspose_conjTranspose]
      rw [hcalc, quad_padBlock]
    rw [hquad]
    exact hA_pd.re_dotProduct_pos hw_ne

/-- **Corollary 7 (`cor:sym_2`)**: If `S` is a strong symmetry of `(H, L)`, `H` and all `L m` are
Hermitian, and `{H, L_m}` generates the entire commutant of `S`, then for every eigenvalue
`α ∈ spectrum ℂ S`, the normalized sector projector `(P.trace)⁻¹ • P`
(where `P = sectorProjector S α`) is the unique NESS in `sectorSubmodule S α α`. -/
theorem unique_isNESS_in_sector_eq_projector_div_dim [Fintype ι]
    {H : Matrix n n ℂ} {L : ι → Matrix n n ℂ} {S : Matrix n n ℂ}
    (hS : IsStrongSymmetry H L S) (hH : H.IsHermitian) (hL : ∀ m, (L m).IsHermitian)
    (hgen : Algebra.adjoin ℂ (insert H (Set.range L)) = commutantSubalgebra S)
    {α : ℂ} (hα : α ∈ spectrum ℂ S) :
    let P := sectorProjector S α
    0 < P.trace.re ∧
      IsNESS H L (P.trace⁻¹ • P) ∧
      P.trace⁻¹ • P ∈ sectorSubmodule S α α ∧
      ∀ {ρ : Matrix n n ℂ}, IsNESS H L ρ → ρ ∈ sectorSubmodule S α α → ρ = P.trace⁻¹ • P := by
  dsimp only
  obtain ⟨U, lam, _, hdiag⟩ := exists_unitary_conj_diagonal_of_mem_unitary hS.mem_unitary
  obtain ⟨i₀, hi₀⟩ : α ∈ Set.range lam := by rwa [← spectrum_eq_range_eigenvalues hdiag]
  have : Nonempty {i : n // lam i = α} := ⟨⟨i₀, hi₀⟩⟩
  have hP_emb : sectorProjector S α = sectorEmbed U lam α 1 := by
    rw [sectorProjector_eq_unitary_conj_diagonal hdiag α, sectorEmbed_apply]
    congr 2; ext i j
    simp only [Matrix.diagonal_apply, padBlock_apply, Matrix.one_apply, Subtype.mk.injEq]
    split_ifs <;> simp_all
  have hP_tr : (sectorProjector S α).trace = (Fintype.card {i : n // lam i = α} : ℂ) := by
    rw [hP_emb, trace_sectorEmbed, Matrix.trace_one]
  have hP_tr_pos : 0 < (sectorProjector S α).trace.re := by
    rw [hP_tr]; simp only [Complex.natCast_re, Nat.cast_pos]; exact Fintype.card_pos
  have hHα : (sectorRestrict U lam α H).IsHermitian := by
    change (sectorRestrict U lam α H)ᴴ = sectorRestrict U lam α H
    rw [← sectorRestrict_conjTranspose, hH.eq]
  have hLα : ∀ m, (sectorRestrict U lam α (L m)).IsHermitian := fun m ↦ by
    change (sectorRestrict U lam α (L m))ᴴ = sectorRestrict U lam α (L m)
    rw [← sectorRestrict_conjTranspose, (hL m).eq]
  have himg : sectorRestrict U lam α '' insert H (Set.range L) =
      insert (sectorRestrict U lam α H) (Set.range fun m ↦ sectorRestrict U lam α (L m)) := by
    rw [Set.image_insert_eq, ← Set.range_comp]; rfl
  have hgenα := adjoin_sectorRestrict_eq_top_of_eq_commutantSubalgebra hdiag hgen α
  rw [himg] at hgenα
  obtain ⟨hmix_α, huniq_α⟩ := unique_isNESS_eq_one_div_card_of_isHermitian hHα hLα hgenα
  have hnorm_eq : (sectorProjector S α).trace⁻¹ • sectorProjector S α =
      sectorEmbed U lam α ((Fintype.card {i : n // lam i = α} : ℂ)⁻¹ • 1) := by
    rw [hP_tr, hP_emb, map_smul]
  have hmix_ness : IsNESS H L ((sectorProjector S α).trace⁻¹ • sectorProjector S α) := by
    rw [hnorm_eq, isNESS_sectorEmbed_iff hS hdiag]; exact hmix_α
  have hmix_sec : (sectorProjector S α).trace⁻¹ • sectorProjector S α ∈ sectorSubmodule S α α := by
    rw [hnorm_eq]; exact sectorEmbed_mem_sectorSubmodule hdiag α _
  refine ⟨hP_tr_pos, hmix_ness, hmix_sec, fun {ρ} hρ_ness hρ_sec ↦ ?_⟩
  have hA : IsNESS (sectorRestrict U lam α H) (fun m ↦ sectorRestrict U lam α (L m))
      (sectorRestrict U lam α ρ) := by
    rw [← isNESS_sectorEmbed_iff hS hdiag, sectorEmbed_sectorRestrict hdiag hρ_sec]; exact hρ_ness
  calc
    ρ = sectorEmbed U lam α (sectorRestrict U lam α ρ) :=
      (sectorEmbed_sectorRestrict hdiag hρ_sec).symm
    _ = sectorEmbed U lam α ((Fintype.card {i : n // lam i = α} : ℂ)⁻¹ • 1) :=
      congr_arg _ (huniq_α hA)
    _ = (sectorProjector S α).trace⁻¹ • sectorProjector S α := hnorm_eq.symm

end SectorUniqueness

end Papers.arxiv_2309_00335
