module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puneesh Deora, Rouzbeh Ghaderi, Hossein
   Taheri, Christos Thrampoulidis, "On the Optimization and Generalization of Multi-head
   Attention", arXiv:2310.12680 (v1), https://arxiv.org/abs/2310.12680v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12680.Defs

/-!
# Single-Head Softmax Attention: Smoothness, Gradient/Hessian Formulas, and Norm Bounds

Smoothness and Fréchet calculus of the softmax map, exact first- and second-order gradient
identities for single-head self-attention $\Phi(\mathbf{X}; \boldsymbol{\theta})$, and Euclidean /
spectral norm bounds on $\nabla \Phi$ and $\nabla^2 \Phi$ under standard Lean axioms.

## Source correspondence

* `model_gradient_bounds.tex`: Lemma `lem:grad and hess singlehead`
  and Proposition `propo:model bounds general`.
* `v1_hessian_bounds_appendix.tex`: Lemma
  `lem:grad and hess singlehead appendix`, Eqs. (`eq: grad softmax`)–(`eq: approx softmax`), and
  Proposition `propo:singlehead`.
-/

public section

namespace Papers.arxiv_2310_12680

open scoped BigOperators InnerProductSpace Matrix NNReal

/-! ### 1. Softmax Calculus and Smoothness of Single-Head Attention -/

/-- Symmetry of the softmax Jacobian matrix $\boldsymbol{\varphi}'(\mathbf{v})$. -/
@[simp]
lemma softmaxJac_transpose {T : ℕ} (v : Fin T → ℝ) : (softmaxJac v)ᵀ = softmaxJac v := by
  ext t τ; by_cases h : t = τ <;> simp [softmaxJac_apply, h, eq_comm, mul_comm]

/-- Smoothness of the vector softmax map $\boldsymbol{\varphi} : \mathbb{R}^T \to \mathbb{R}^T$. -/
theorem contDiff_softmaxVec {T : ℕ} {n : WithTop ℕ∞} : ContDiff ℝ n (softmaxVec (T := T)) := by
  rw [contDiff_pi]; intro t
  rw [show (fun v : Fin T → ℝ ↦ softmaxVec v t) =
      fun v ↦ Real.exp (v t) / ∑ τ : Fin T, Real.exp (v τ) by ext v; exact softmaxVec_apply v t]
  exact ContDiff.div (Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin T ↦ ℝ) t))
    (ContDiff.sum fun τ _ ↦ Real.contDiff_exp.comp (contDiff_apply ℝ (fun _ : Fin T ↦ ℝ) τ))
    fun v ↦ (Finset.sum_exp_pos ⟨t, Finset.mem_univ t⟩ v).ne'

/-- Fréchet differentiability of `softmaxVec` with Jacobian `softmaxJac v`. -/
theorem hasFDerivAt_softmaxVec {T : ℕ} (v : Fin T → ℝ) :
    HasFDerivAt softmaxVec (LinearMap.toContinuousLinearMap (Matrix.toLin' (softmaxJac v))) v := by
  set L : (Fin T → ℝ) →L[ℝ] (Fin T → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (softmaxJac v))
  rw [show L = ContinuousLinearMap.pi fun t ↦ ContinuousLinearMap.proj t ∘L L by ext; rfl,
    hasFDerivAt_pi]
  intro t
  set S : (Fin T → ℝ) → ℝ := fun w ↦ ∑ τ : Fin T, Real.exp (w τ)
  have hS : S v ≠ 0 := (Finset.sum_exp_pos ⟨t, Finset.mem_univ t⟩ v).ne'
  have hexp : ∀ τ : Fin T, HasFDerivAt (fun w : Fin T → ℝ ↦ Real.exp (w τ))
      (Real.exp (v τ) • (ContinuousLinearMap.proj τ : (Fin T → ℝ) →L[ℝ] ℝ)) v := fun τ ↦
    HasDerivAt.comp_hasFDerivAt (f := (ContinuousLinearMap.proj τ : (Fin T → ℝ) →L[ℝ] ℝ)) v
      (Real.hasDerivAt_exp (v τ))
      (ContinuousLinearMap.proj τ : (Fin T → ℝ) →L[ℝ] ℝ).hasFDerivAt
  have hinv := (hasDerivAt_inv hS).comp_hasFDerivAt (f := S) v
    (HasFDerivAt.fun_sum fun τ (_ : τ ∈ Finset.univ) ↦ hexp τ)
  rw [show (fun w : Fin T → ℝ ↦ softmaxVec w t) = fun w ↦ Real.exp (w t) * (S w)⁻¹ by
    ext w; simp [softmaxVec_apply, S, div_eq_mul_inv]]
  refine ((hexp t).mul hinv).congr_fderiv ?_; ext δ
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.comp_apply, L, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, softmaxJac_apply, softmaxVec_apply, smul_eq_mul]
  have hsum : ∑ x : Fin T, ((if t = x then Real.exp (v t) / S v else 0) -
      Real.exp (v t) / S v * (Real.exp (v x) / S v)) * δ x = Real.exp (v t) / S v * δ t -
        Real.exp (v t) / S v * ((∑ x : Fin T, Real.exp (v x) * δ x) / S v) := by
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Finset.sum_div]
    congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change Real.exp (v t) * (-(S v ^ 2)⁻¹ * ∑ x : Fin T, Real.exp (v x) * δ x) +
      (S v)⁻¹ * (Real.exp (v t) * δ t) = _
  rw [hsum]; field_simp [hS]; ring

/-- Directional derivative formula $\mathrm{D}\boldsymbol{\varphi}(\mathbf{v})[\boldsymbol{\delta}]
= \boldsymbol{\varphi}'(\mathbf{v}) \boldsymbol{\delta}$ for the softmax map. -/
theorem fderiv_softmaxVec_apply {T : ℕ} (v δ : Fin T → ℝ) :
    fderiv ℝ softmaxVec v δ = (softmaxJac v).mulVec δ := by
  rw [(hasFDerivAt_softmaxVec v).fderiv]; rfl

private lemma attnLogits_eq_mulVec {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (W : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) : (X * W * Xᵀ) t = (X * Wᵀ).mulVec (X t) := by
  ext τ; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private noncomputable def logitsCLM {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ) (x : Fin d → ℝ) :
    SingleHeadSpace T d →L[ℝ] (Fin T → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun θ ↦ (X * (projW θ)ᵀ).mulVec x
      map_add' := fun _ _ ↦ by
        ext; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, add_mul, mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        ext; simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Matrix.mul_apply, Matrix.transpose_apply, projW_apply, WithLp.ofLp_smul, Finset.mul_sum,
          Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring }

/-- Smoothness of the single-head self-attention model $\Phi(\mathbf{X}; \boldsymbol{\theta})$. -/
theorem contDiff_singleHeadAttn {T d : ℕ} {n : WithTop ℕ∞} (X : Matrix (Fin T) (Fin d) ℝ) :
    ContDiff ℝ n (singleHeadAttn X) := by
  rw [show singleHeadAttn X = fun θ : SingleHeadSpace T d ↦ ∑ t : Fin T, ∑ j : Fin d,
      θ.ofLp (Sum.inl (t, j)) * ∑ τ : Fin T, softmaxVec (logitsCLM X (X t) θ) τ * X τ j by
    ext θ; simp [singleHeadAttn_def, matFrobInner_def, Matrix.mul_apply, attnLogits_eq_mulVec,
      logitsCLM]]
  exact ContDiff.sum fun t _ ↦ ContDiff.sum fun j _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl (t, j)) : SingleHeadSpace T d →L[ℝ] ℝ).contDiff.mul
      (ContDiff.sum fun τ _ ↦ (((contDiff_apply ℝ (fun _ : Fin T ↦ ℝ) τ).comp
        contDiff_softmaxVec).comp (logitsCLM X (X t)).contDiff).mul contDiff_const)

/-! ### 2. First- and Second-Order Single-Head Gradient Formulas -/

private lemma mkHeadParam_sum {ι : Type*} {T d : ℕ} (s : Finset ι)
    (U : ι → Matrix (Fin T) (Fin d) ℝ) (W : ι → Matrix (Fin d) (Fin d) ℝ) :
    mkHeadParam (∑ i ∈ s, U i) (∑ i ∈ s, W i) = ∑ i ∈ s, mkHeadParam (U i) (W i) := by
  ext idx; rcases idx with ⟨_, _⟩ | ⟨_, _⟩ <;> simp [Matrix.sum_apply]

private lemma hasGradientAt_sum {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s : Finset ι) {f : ι → E → ℝ} {f' : ι → E} {x : E}
    (h : ∀ i ∈ s, HasGradientAt (f i) (f' i) x) :
    HasGradientAt (fun y ↦ ∑ i ∈ s, f i y) (∑ i ∈ s, f' i) x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sum]
  exact HasFDerivAt.fun_sum fun i hi ↦ hasGradientAt_iff_hasFDerivAt.mp (h i hi)

private lemma hasGradientAt_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y - g y) (f' - g') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_sub]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).sub (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma hasGradientAt_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (c : ℝ) {f : E → ℝ} {f' x : E} (hf : HasGradientAt f f' x) :
    HasGradientAt (fun y ↦ c * f y) (c • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).const_mul c

private lemma hasGradientAt_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f g : E → ℝ} {f' g' x : E}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun y ↦ f y * g y) (f x • g' + g x • f') x := by
  rw [hasGradientAt_iff_hasFDerivAt, map_add, map_smul, map_smul]
  exact (hasGradientAt_iff_hasFDerivAt.mp hf).mul (hasGradientAt_iff_hasFDerivAt.mp hg)

private lemma dotProduct_transpose_mul_mulVec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : Fin m → ℝ) (b : Fin n → ℝ) : dotProduct (Aᵀ.mulVec y) b = dotProduct (A.mulVec b) y := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dotProduct_softmaxJac_logits_eq_matFrobInner {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (g p : Fin T → ℝ) (x : Fin d → ℝ)
    (ΔW : Matrix (Fin d) (Fin d) ℝ) :
    dotProduct p ((softmaxJac g).mulVec ((X * ΔWᵀ).mulVec x)) =
      matFrobInner (Matrix.vecMulVec x ((Xᵀ * softmaxJac g).mulVec p)) ΔW := by
  conv_lhs => rw [dotProduct_comm, ← softmaxJac_transpose g, dotProduct_transpose_mul_mulVec]
  rw [← Matrix.mulVec_mulVec x X ΔWᵀ, dotProduct_comm, ← dotProduct_transpose_mul_mulVec,
    Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, matFrobInner_def,
    Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasGradientAt_dotProduct_softmaxVec {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (p : Fin T → ℝ) (x : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    HasGradientAt (fun θ' : SingleHeadSpace T d ↦
        dotProduct p (softmaxVec ((X * (projW θ')ᵀ).mulVec x)))
      (mkHeadParam 0
        (Matrix.vecMulVec x ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec x)).mulVec p))) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  set g := (X * (projW θ)ᵀ).mulVec x
  set Ldot : (Fin T → ℝ) →L[ℝ] ℝ := ∑ τ : Fin T, p τ • ContinuousLinearMap.proj τ
  rw [show (fun θ' : SingleHeadSpace T d ↦ dotProduct p (softmaxVec ((X * (projW θ')ᵀ).mulVec x))) =
      fun θ' ↦ Ldot (softmaxVec (logitsCLM X x θ')) by ext; simp [Ldot, logitsCLM, dotProduct]]
  refine (Ldot.hasFDerivAt.comp θ
    ((hasFDerivAt_softmaxVec g).comp θ (logitsCLM X x).hasFDerivAt)).congr_fderiv ?_; ext δ
  have hL : (Ldot ∘L LinearMap.toContinuousLinearMap (Matrix.toLin' (softmaxJac g)) ∘L
      logitsCLM X x) δ = dotProduct p ((softmaxJac g).mulVec ((X * (projW δ)ᵀ).mulVec x)) := by
    simp [Ldot, logitsCLM, dotProduct, Matrix.toLin'_apply]
  rw [hL, dotProduct_softmaxJac_logits_eq_matFrobInner, InnerProductSpace.toDual_apply_apply]
  conv_rhs => rw [← mkHeadParam_projU_projW δ]
  rw [inner_mkHeadParam]; simp [matFrobInner_def]

private lemma hasGradientAt_matFrobInner_projU {T d : ℕ} (M : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) :
    HasGradientAt (fun θ' : SingleHeadSpace T d ↦ matFrobInner (projU θ') M)
      (mkHeadParam M 0) θ := by
  rw [hasGradientAt_iff_hasFDerivAt, show (fun θ' : SingleHeadSpace T d ↦ matFrobInner (projU θ') M)
      = ⇑((InnerProductSpace.toDual ℝ (SingleHeadSpace T d)) (mkHeadParam M 0)) by
    ext θ'; rw [InnerProductSpace.toDual_apply_apply]
    conv_rhs => rw [← mkHeadParam_projU_projW θ']
    rw [inner_mkHeadParam]; simp [matFrobInner_def, mul_comm]]
  exact ((InnerProductSpace.toDual ℝ (SingleHeadSpace T d)) (mkHeadParam M 0)).hasFDerivAt

private lemma hasGradientAt_projU_mulVec_dotProduct_softmaxVec {T d : ℕ}
    (M X : Matrix (Fin T) (Fin d) ℝ) (t : Fin T) (x : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    HasGradientAt
      (fun θ' : SingleHeadSpace T d ↦
        dotProduct (M.mulVec (projU θ' t)) (softmaxVec ((X * (projW θ')ᵀ).mulVec x)))
      (mkHeadParam
        (Matrix.of fun t' j ↦
          if t' = t then (Mᵀ.mulVec (softmaxVec ((X * (projW θ)ᵀ).mulVec x))) j else 0)
        (Matrix.vecMulVec x
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec x)).mulVec (M.mulVec (projU θ t))))) θ := by
  set g := (X * (projW θ)ᵀ).mulVec x
  rw [show (fun θ' : SingleHeadSpace T d ↦
      dotProduct (M.mulVec (projU θ' t)) (softmaxVec ((X * (projW θ')ᵀ).mulVec x))) =
      fun θ' ↦ ∑ τ : Fin T, (M.mulVec (projU θ' t) τ) *
        dotProduct (Pi.single τ 1) (softmaxVec ((X * (projW θ')ᵀ).mulVec x)) by
    ext θ'; simp only [dotProduct, Pi.single_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]]
  have hτ : ∀ τ : Fin T, HasGradientAt
      (fun θ' : SingleHeadSpace T d ↦ (M.mulVec (projU θ' t) τ) *
        dotProduct (Pi.single τ 1) (softmaxVec ((X * (projW θ')ᵀ).mulVec x)))
      (mkHeadParam (Matrix.of fun t' j ↦ if t' = t then softmaxVec g τ * M τ j else 0)
        ((M.mulVec (projU θ t) τ) •
          Matrix.vecMulVec x ((Xᵀ * softmaxJac g).mulVec (Pi.single τ 1)))) θ := fun τ ↦ by
    have hA : HasGradientAt (fun θ' : SingleHeadSpace T d ↦ M.mulVec (projU θ' t) τ)
        (mkHeadParam (Matrix.of fun t' j ↦ if t' = t then M τ j else 0) 0) θ := by
      rw [show (fun θ' : SingleHeadSpace T d ↦ M.mulVec (projU θ' t) τ) =
          fun θ' ↦ matFrobInner (projU θ') (Matrix.of fun t' j ↦ if t' = t then M τ j else 0) by
        ext; simp [matFrobInner_def, Matrix.mulVec, dotProduct, mul_comm]]
      exact hasGradientAt_matFrobInner_projU _ θ
    convert hasGradientAt_mul hA (hasGradientAt_dotProduct_softmaxVec X (Pi.single τ 1) x θ) using 1
    ext idx; rcases idx with ⟨t', j⟩ | ⟨i, k⟩
    · by_cases ht : t' = t <;> simp [ht, single_dotProduct, g]
    · simp [g]
  convert hasGradientAt_sum Finset.univ fun τ _ ↦ hτ τ using 1
  rw [← mkHeadParam_sum]; congr 1
  · ext t' j; by_cases ht : t' = t
    · subst ht; simp [Matrix.sum_apply, Matrix.mulVec, dotProduct, mul_comm, g]
    · simp [Matrix.sum_apply, ht]
  · ext i k
    have hlin : (Xᵀ * softmaxJac g).mulVec (M.mulVec (projU θ t)) =
        ∑ τ : Fin T, (M.mulVec (projU θ t) τ) • (Xᵀ * softmaxJac g).mulVec (Pi.single τ 1) := by
      conv_lhs => rw [show M.mulVec (projU θ t) =
        ∑ τ : Fin T, (M.mulVec (projU θ t) τ) • Pi.single τ 1 by ext; simp [Pi.single_apply]]
      simp [Matrix.mulVec_sum, Matrix.mulVec_smul]
    rw [hlin]; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma hasGradientAt_singleHeadAttn {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) :
    HasGradientAt (singleHeadAttn X)
      (mkHeadParam (rowSoftmax (X * projW θ * Xᵀ) * X)
        (∑ t : Fin T, Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec (projU θ t)))) θ := by
  rw [show singleHeadAttn X = fun θ' : SingleHeadSpace T d ↦ ∑ t : Fin T,
      dotProduct (X.mulVec (projU θ' t)) (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) by
    ext θ'; simp only [singleHeadAttn_def, matFrobInner_def, Matrix.mul_apply, rowSoftmax_apply,
      attnLogits_eq_mulVec, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring]
  convert hasGradientAt_sum Finset.univ fun t _ ↦
    hasGradientAt_projU_mulVec_dotProduct_softmaxVec X X t (X t) θ using 1
  rw [← mkHeadParam_sum]; congr 1
  · ext t j; simp [Matrix.sum_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, rowSoftmax_apply,
      attnLogits_eq_mulVec, mul_comm]
  · exact Finset.sum_congr rfl fun _ _ ↦ by rw [Matrix.mulVec_mulVec]

/-- Combined Euclidean gradient formula for the single-head attention model
$\Phi(\mathbf{X}; \boldsymbol{\theta})$. -/
theorem gradient_singleHeadAttn {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) :
    gradient (singleHeadAttn X) θ =
      mkHeadParam (rowSoftmax (X * projW θ * Xᵀ) * X)
        (∑ t : Fin T, Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec (projU θ t))) :=
  (hasGradientAt_singleHeadAttn X θ).gradient

/-- Projection onto $\mathbf{U}$ of $\nabla \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\nabla_{\mathbf{U}} \Phi(\mathbf{X}; \boldsymbol{\theta}) =
\boldsymbol{\varphi}(\mathbf{X} \mathbf{W} \mathbf{X}^\top) \mathbf{X}$. -/
theorem projU_gradient_singleHeadAttn {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) :
    projU (gradient (singleHeadAttn X) θ) = rowSoftmax (X * projW θ * Xᵀ) * X := by
  rw [gradient_singleHeadAttn, projU_mkHeadParam]

/-- Projection onto $\mathbf{W}$ of $\nabla \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\nabla_{\mathbf{W}} \Phi(\mathbf{X}; \boldsymbol{\theta}) =
\sum_{t=1}^T \mathbf{x}_t \mathbf{u}_t^\top \mathbf{X}^\top
\boldsymbol{\varphi}'(\mathbf{X} \mathbf{W}^\top \mathbf{x}_t) \mathbf{X}$. -/
theorem projW_gradient_singleHeadAttn {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) :
    projW (gradient (singleHeadAttn X) θ) =
      ∑ t : Fin T, Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec (projU θ t)) := by
  rw [gradient_singleHeadAttn, projW_mkHeadParam]

private lemma hasGradientAt_bilinear_projU_singleHeadAttn {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (a : Fin T → ℝ) (b : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    HasGradientAt
      (fun θ' : SingleHeadSpace T d ↦
        dotProduct a ((projU (gradient (singleHeadAttn X) θ')).mulVec b))
      (mkHeadParam 0 (∑ t : Fin T, a t • Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec b))) θ := by
  rw [show (fun θ' : SingleHeadSpace T d ↦
      dotProduct a ((projU (gradient (singleHeadAttn X) θ')).mulVec b)) = fun θ' ↦ ∑ t : Fin T,
        a t * dotProduct (X.mulVec b) (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) by
    ext θ'; simp only [projU_gradient_singleHeadAttn, dotProduct, Matrix.mulVec, Matrix.mul_apply,
      rowSoftmax_apply, attnLogits_eq_mulVec]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; congr 1; simp only [Finset.sum_mul]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      by ring]
  convert hasGradientAt_sum Finset.univ fun t _ ↦
    hasGradientAt_const_mul (a t) (hasGradientAt_dotProduct_softmaxVec X (X.mulVec b) (X t) θ)
      using 1
  ext idx; rcases idx with ⟨_, _⟩ | ⟨_, _⟩
  · simp [WithLp.ofLp_sum]
  · simp [WithLp.ofLp_sum, Matrix.sum_apply, Matrix.mulVec_mulVec]

/-- Mixed directional $\mathbf{W}$-gradient block formula
$\nabla_{\mathbf{W}} \langle \mathbf{a}, \nabla_{\mathbf{U}} \Phi(\mathbf{X}; \boldsymbol{\theta})
\mathbf{b} \rangle = \sum_{t=1}^T a_t \mathbf{x}_t \mathbf{b}^\top \mathbf{X}^\top
\boldsymbol{\varphi}'(\mathbf{X} \mathbf{W}^\top \mathbf{x}_t) \mathbf{X}$. -/
theorem projW_gradient_bilinear_projU_singleHeadAttn {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (a : Fin T → ℝ) (b : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    projW (gradient (fun θ' ↦
        dotProduct a ((projU (gradient (singleHeadAttn X) θ')).mulVec b)) θ) =
      ∑ t : Fin T, a t • Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec b) := by
  rw [(hasGradientAt_bilinear_projU_singleHeadAttn X a b θ).gradient, projW_mkHeadParam]

private lemma dotProduct_softmaxJac_mulVec_eq {T : ℕ} (q g u : Fin T → ℝ) :
    dotProduct q ((softmaxJac g).mulVec u) =
      dotProduct ((Matrix.diagonal q).mulVec u) (softmaxVec g) -
        dotProduct q (softmaxVec g) * dotProduct u (softmaxVec g) := by
  have hlhs : dotProduct q ((softmaxJac g).mulVec u) = (∑ τ : Fin T, q τ * u τ * softmaxVec g τ) -
      ∑ τ : Fin T, ∑ s : Fin T, q τ * softmaxVec g τ * (u s * softmaxVec g s) := by
    simp only [dotProduct, Matrix.mulVec, softmaxJac_apply, sub_mul, mul_sub,
      Finset.sum_sub_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlhs, show dotProduct ((Matrix.diagonal q).mulVec u) (softmaxVec g) =
      ∑ τ : Fin T, q τ * u τ * softmaxVec g τ by
    simp [dotProduct, Matrix.mulVec, Matrix.diagonal_apply, mul_assoc],
    show dotProduct q (softmaxVec g) * dotProduct u (softmaxVec g) =
      ∑ τ : Fin T, ∑ s : Fin T, q τ * softmaxVec g τ * (u s * softmaxVec g s) by
    simp only [dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦
      Finset.mul_sum _ _ _]

private lemma dotProduct_projW_gradient_mulVec_eq {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (b c : Fin d → ℝ) (θ' : SingleHeadSpace T d) :
    dotProduct c ((projW (gradient (singleHeadAttn X) θ')).mulVec b) =
      ∑ t : Fin T, dotProduct c (X t) *
        (dotProduct ((Matrix.diagonal (X.mulVec b) * X).mulVec (projU θ' t))
          (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) -
        dotProduct (X.mulVec b) (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) *
          dotProduct (X.mulVec (projU θ' t)) (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t)))) := by
  rw [projW_gradient_singleHeadAttn]; simp only [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  set gt := (X * (projW θ')ᵀ).mulVec (X t); set q := X.mulVec b; set uX := X.mulVec (projU θ' t)
  have hvec : dotProduct c
      ((Matrix.vecMulVec (X t) ((Xᵀ * softmaxJac gt * X).mulVec (projU θ' t))).mulVec b) =
      dotProduct c (X t) * dotProduct q ((softmaxJac gt).mulVec uX) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hv1 : ∀ x w : Fin d → ℝ, dotProduct c ((Matrix.vecMulVec x w).mulVec b) =
        dotProduct c x * dotProduct w b := fun x w ↦ by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hv1, dotProduct_transpose_mul_mulVec]
  rw [hvec, dotProduct_softmaxJac_mulVec_eq q gt uX, ← Matrix.mulVec_mulVec]

private noncomputable def bilinearWDVec {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) (b : Fin d → ℝ) (t : Fin T) : Fin T → ℝ :=
  let gt := (X * (projW θ)ᵀ).mulVec (X t)
  (Matrix.diagonal (X.mulVec b)).mulVec (X.mulVec (projU θ t)) -
    dotProduct (X.mulVec b) (softmaxVec gt) • X.mulVec (projU θ t) -
    dotProduct (X.mulVec (projU θ t)) (softmaxVec gt) • X.mulVec b

private lemma hasGradientAt_bilinear_projW_singleHeadAttn {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (b c : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    HasGradientAt
      (fun θ' : SingleHeadSpace T d ↦
        dotProduct c ((projW (gradient (singleHeadAttn X) θ')).mulVec b))
      (mkHeadParam
        (Matrix.of fun t j ↦ dotProduct c (X t) *
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec b) j)
        (∑ t : Fin T, dotProduct c (X t) • Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t))).mulVec
            (bilinearWDVec X θ b t)))) θ := by
  rw [funext (dotProduct_projW_gradient_mulVec_eq X b c)]
  set q := X.mulVec b
  have hterm : ∀ t : Fin T, HasGradientAt
      (fun θ' : SingleHeadSpace T d ↦ dotProduct c (X t) *
        (dotProduct ((Matrix.diagonal q * X).mulVec (projU θ' t))
          (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) -
        dotProduct q (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t))) *
          dotProduct (X.mulVec (projU θ' t)) (softmaxVec ((X * (projW θ')ᵀ).mulVec (X t)))))
      (mkHeadParam
        (Matrix.of fun t' j ↦ if t' = t then dotProduct c (X t) *
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec b) j else 0)
        (dotProduct c (X t) • Matrix.vecMulVec (X t)
          ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t))).mulVec
            (bilinearWDVec X θ b t)))) θ := fun t ↦ by
    set gt := (X * (projW θ)ᵀ).mulVec (X t)
    convert hasGradientAt_const_mul (dotProduct c (X t)) (hasGradientAt_sub
      (hasGradientAt_projU_mulVec_dotProduct_softmaxVec (Matrix.diagonal q * X) X t (X t) θ)
      (hasGradientAt_mul (hasGradientAt_dotProduct_softmaxVec X q (X t) θ)
        (hasGradientAt_projU_mulVec_dotProduct_softmaxVec X X t (X t) θ))) using 1
    ext idx; rcases idx with ⟨t', j⟩ | ⟨_, _⟩
    · by_cases ht : t' = t
      · subst ht
        simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply,
          Pi.sub_apply, Pi.add_apply, smul_eq_mul, mkHeadParam_apply_inl, Matrix.of_apply,
          ↓reduceIte, Matrix.zero_apply, mul_zero, add_zero, Matrix.transpose_mul,
          Matrix.diagonal_transpose]
        congr 1; rw [← Matrix.mulVec_mulVec (softmaxVec gt) Xᵀ (Matrix.diagonal q),
          ← Matrix.mulVec_mulVec b (Xᵀ * softmaxJac gt) X,
          ← Matrix.mulVec_mulVec q Xᵀ (softmaxJac gt)]
        have hdiag_vec : (Matrix.diagonal q).mulVec (softmaxVec gt) =
            fun τ ↦ q τ * softmaxVec gt τ := by
          ext τ; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
        have hjac_q : (softmaxJac gt).mulVec q =
            (fun τ ↦ q τ * softmaxVec gt τ) - dotProduct q (softmaxVec gt) • softmaxVec gt := by
          ext τ; simp only [Matrix.mulVec, dotProduct, softmaxJac_apply, Pi.sub_apply,
            Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          rw [mul_comm (softmaxVec gt τ) (q τ)]; congr 1; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        change (Xᵀ.mulVec ((softmaxJac gt).mulVec q)) j =
          (Xᵀ.mulVec ((Matrix.diagonal q).mulVec (softmaxVec gt))) j -
            dotProduct q (softmaxVec gt) * (Xᵀ.mulVec (softmaxVec gt)) j
        rw [hdiag_vec, hjac_q, Matrix.mulVec_sub, Matrix.mulVec_smul]; rfl
      · simp [ht]
    · simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, WithLp.ofLp_add, Pi.smul_apply, Pi.sub_apply,
        Pi.add_apply, smul_eq_mul, mkHeadParam_apply_inr, Matrix.smul_apply, Matrix.vecMulVec_apply,
        bilinearWDVec, Matrix.mulVec_sub, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, gt, q]
      ring
  convert hasGradientAt_sum Finset.univ fun t _ ↦ hterm t using 1
  rw [← mkHeadParam_sum]; congr 1; ext t j; simp [Matrix.sum_apply]

/-- Directional second-order $\mathbf{W}$-block formula
$\nabla_{\mathbf{W}} \langle \mathbf{c}, \nabla_{\mathbf{W}} \Phi(\mathbf{X}; \boldsymbol{\theta})
\mathbf{b} \rangle = \sum_{t=1}^T (\mathbf{c}^\top \mathbf{x}_t) \mathbf{x}_t \mathbf{d}_t^\top
\boldsymbol{\varphi}'(\mathbf{X} \mathbf{W}^\top \mathbf{x}_t) \mathbf{X}$. -/
theorem projW_gradient_bilinear_projW_singleHeadAttn {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (b c : Fin d → ℝ) (θ : SingleHeadSpace T d) :
    projW (gradient (fun θ' ↦
        dotProduct c ((projW (gradient (singleHeadAttn X) θ')).mulVec b)) θ) =
      ∑ t : Fin T, dotProduct c (X t) • Matrix.vecMulVec (X t)
        ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t))).mulVec
          ((Matrix.diagonal (X.mulVec b)).mulVec (X.mulVec (projU θ t)) -
            dotProduct (X.mulVec b) (softmaxVec ((X * (projW θ)ᵀ).mulVec (X t))) •
              X.mulVec (projU θ t) -
            dotProduct (X.mulVec (projU θ t)) (softmaxVec ((X * (projW θ)ᵀ).mulVec (X t))) •
              X.mulVec b)) := by
  rw [(hasGradientAt_bilinear_projW_singleHeadAttn X b c θ).gradient, projW_mkHeadParam]; rfl

/-! ### 3. Matrix/Operator Norm Helpers and Single-Head Gradient/Hessian Bounds -/

/-- Nonnegativity of `matFrobNorm`. -/
lemma matFrobNorm_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matFrobNorm A := by
  rw [matFrobNorm_def]; exact Real.sqrt_nonneg _

/-- Nonnegativity of `matNormTwoInfty`. -/
lemma matNormTwoInfty_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matNormTwoInfty A := by
  rw [matNormTwoInfty_def]; exact NNReal.coe_nonneg _

/-- Nonnegativity of `matNormOneInfty`. -/
lemma matNormOneInfty_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ matNormOneInfty A := by
  rw [matNormOneInfty_def]; exact NNReal.coe_nonneg _

/-- Nonnegativity of `vecNormInfty`. -/
lemma vecNormInfty_nonneg {T : ℕ} (v : Fin T → ℝ) : 0 ≤ vecNormInfty v := by
  rw [vecNormInfty_def]; exact NNReal.coe_nonneg _

private lemma softmaxVec_nonneg {T : ℕ} (g : Fin T → ℝ) (τ : Fin T) : 0 ≤ softmaxVec g τ := by
  rw [softmaxVec_def]; exact Finset.softmax_nonneg _ g τ

/-- Operator-norm bound for a self-adjoint Hilbert-space operator from its quadratic form. -/
theorem opNorm_le_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {A : E →L[ℝ] E} (hA : IsSelfAdjoint A) {C : ℝ} (hC : 0 ≤ C)
    (hq : ∀ v : E, |⟪A v, v⟫_ℝ| ≤ C * ‖v‖ ^ 2) : ‖A‖ ≤ C := by
  refine A.opNorm_le_bound hC fun v ↦ ?_
  by_cases hv : ‖v‖ = 0
  · rw [norm_eq_zero.mp hv, map_zero, norm_zero, mul_zero]
  by_cases hAv : ‖A v‖ = 0
  · rw [hAv]; positivity
  set u := ‖v‖⁻¹ • v; set w := ‖A v‖⁻¹ • A v
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, inv_mul_cancel₀ hv]
  have hw : ‖w‖ = 1 := by simp [w, norm_smul, inv_mul_cancel₀ hAv]
  have hsym : ⟪A w, u⟫_ℝ = ⟪A u, w⟫_ℝ := by simpa [real_inner_comm] using hA.isSymmetric w u
  have hpol : 4 * ⟪A u, w⟫_ℝ = ⟪A (u + w), u + w⟫_ℝ - ⟪A (u - w), u - w⟫_ℝ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      hsym]; ring
  have hpar := parallelogram_law_with_norm ℝ u w; rw [hu, hw] at hpar
  have huw : ⟪A u, w⟫_ℝ = ‖A v‖ / ‖v‖ := by
    simp only [u, w, map_smul, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]; field_simp [hv, hAv]
  exact (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv))).mp
    (by nlinarith [le_abs_self ⟪A (u + w), u + w⟫_ℝ, neg_le_abs ⟪A (u - w), u - w⟫_ℝ,
      hq (u + w), hq (u - w)])

private lemma norm_tokenRow_le_matNormTwoInfty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) : ‖tokenRow A i‖ ≤ matNormTwoInfty A := by
  rw [matNormTwoInfty_def]
  exact_mod_cast Finset.le_sup (f := fun k : Fin m ↦ ‖tokenRow A k‖₊) (Finset.mem_univ i)

private lemma matNormTwoInfty_le_of_forall {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i : Fin m, ‖tokenRow A i‖ ≤ C) : matNormTwoInfty A ≤ C := by
  rw [matNormTwoInfty_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro i _; exact_mod_cast h i

private lemma abs_entry_le_matNormOneInfty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ matNormOneInfty A := by
  rw [matNormOneInfty_def, ← Real.norm_eq_abs]
  exact_mod_cast Finset.le_sup (f := fun p : Fin m × Fin n ↦ ‖A p.1 p.2‖₊) (Finset.mem_univ (i, j))

private lemma abs_entry_le_norm_tokenRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) : |A i j| ≤ ‖tokenRow A i‖ := by
  have hsq : A i j ^ 2 ≤ ‖tokenRow A i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact le_trans (by simp)
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖(tokenRow A i).ofLp k‖) (Finset.mem_univ j))
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq

private lemma matNormOneInfty_le_matNormTwoInfty {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matNormOneInfty A ≤ matNormTwoInfty A := by
  rw [matNormOneInfty_def, ← NNReal.coe_mk (matNormTwoInfty A) (matNormTwoInfty_nonneg A),
    NNReal.coe_le_coe, Finset.sup_le_iff]
  intro ⟨i, j⟩ _
  have h := le_trans (abs_entry_le_norm_tokenRow A i j) (norm_tokenRow_le_matNormTwoInfty A i)
  rw [← Real.norm_eq_abs] at h; exact_mod_cast h

private lemma abs_le_vecNormInfty {T : ℕ} (v : Fin T → ℝ) (t : Fin T) :
    |v t| ≤ vecNormInfty v := by
  rw [vecNormInfty_def, ← Real.norm_eq_abs]
  exact_mod_cast Finset.le_sup (f := fun τ : Fin T ↦ ‖v τ‖₊) (Finset.mem_univ t)

private lemma vecNormInfty_le_of_forall {T : ℕ} {v : Fin T → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : Fin T, |v t| ≤ C) : vecNormInfty v ≤ C := by
  rw [vecNormInfty_def, ← NNReal.coe_mk C hC, NNReal.coe_le_coe, Finset.sup_le_iff]
  intro t _; have ht := h t; rw [← Real.norm_eq_abs] at ht; exact_mod_cast ht

private lemma vecNormInfty_mulVec_le {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (v : Fin d → ℝ) : vecNormInfty (X.mulVec v) ≤ matNormTwoInfty X * ‖WithLp.toLp 2 v‖ :=
  vecNormInfty_le_of_forall (mul_nonneg (matNormTwoInfty_nonneg X) (norm_nonneg _)) fun t ↦ by
    rw [show (X.mulVec v) t = ⟪tokenRow X t, WithLp.toLp 2 v⟫_ℝ by
      simp [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, mul_comm]]
    exact le_trans (abs_real_inner_le_norm _ _)
      (mul_le_mul_of_nonneg_right (norm_tokenRow_le_matNormTwoInfty X t) (norm_nonneg _))

private lemma sum_softmaxVec_le_one {T : ℕ} (g : Fin T → ℝ) : ∑ τ : Fin T, softmaxVec g τ ≤ 1 := by
  rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin T)) with hemp | hne
  · simp [hemp]
  · rw [softmaxVec_def, Finset.sum_softmax hne g]

private lemma abs_dotProduct_softmaxVec_le {T : ℕ} (y g : Fin T → ℝ) :
    |dotProduct y (softmaxVec g)| ≤ vecNormInfty y := by
  have h1 : |∑ τ : Fin T, y τ * softmaxVec g τ| ≤ ∑ τ : Fin T, |y τ| * softmaxVec g τ :=
    le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun τ _ ↦ by
      rw [abs_mul, abs_of_nonneg (softmaxVec_nonneg g τ)])
  have h2 : ∑ τ : Fin T, |y τ| * softmaxVec g τ ≤ vecNormInfty y * ∑ τ : Fin T, softmaxVec g τ := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun τ _ ↦
      mul_le_mul_of_nonneg_right (abs_le_vecNormInfty y τ) (softmaxVec_nonneg g τ)
  simpa [dotProduct] using le_trans h1 (le_trans h2
    (mul_le_mul_of_nonneg_left (sum_softmaxVec_le_one g) (vecNormInfty_nonneg y)))

private lemma norm_transpose_mul_softmaxJac_mulVec_le {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (g z : Fin T → ℝ) :
    ‖WithLp.toLp 2 ((Xᵀ * softmaxJac g).mulVec z)‖ ≤ 2 * vecNormInfty z * matNormTwoInfty X := by
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 ((Xᵀ * softmaxJac g).mulVec z)
  set q := X.mulVec u.ofLp
  have hnorm_sq : ‖u‖ ^ 2 = dotProduct q ((softmaxJac g).mulVec z) := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [show u.ofLp ⬝ᵥ u.ofLp = dotProduct u.ofLp ((Xᵀ * softmaxJac g).mulVec z) from rfl,
      dotProduct_comm, ← Matrix.mulVec_mulVec, dotProduct_transpose_mul_mulVec]
  have hexp := dotProduct_softmaxJac_mulVec_eq q g z
  rw [show (Matrix.diagonal q).mulVec z = fun τ ↦ q τ * z τ by
    ext; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]] at hexp
  have hI : |dotProduct (fun τ ↦ q τ * z τ) (softmaxVec g)| ≤ vecNormInfty q * vecNormInfty z :=
    le_trans (abs_dotProduct_softmaxVec_le _ g)
      (vecNormInfty_le_of_forall (mul_nonneg (vecNormInfty_nonneg q) (vecNormInfty_nonneg z))
        fun τ ↦ by
          rw [abs_mul]; exact mul_le_mul (abs_le_vecNormInfty q τ) (abs_le_vecNormInfty z τ)
            (abs_nonneg _) (vecNormInfty_nonneg q))
  have hII : |dotProduct q (softmaxVec g) * dotProduct z (softmaxVec g)| ≤
      vecNormInfty q * vecNormInfty z := by
    rw [abs_mul]; exact mul_le_mul (abs_dotProduct_softmaxVec_le q g)
      (abs_dotProduct_softmaxVec_le z g) (abs_nonneg _) (vecNormInfty_nonneg q)
  have hmul_q := mul_le_mul_of_nonneg_left (vecNormInfty_mulVec_le X u.ofLp)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (vecNormInfty_nonneg z))
  have hC : 0 ≤ 2 * vecNormInfty z * matNormTwoInfty X :=
    mul_nonneg (mul_nonneg (by norm_num) (vecNormInfty_nonneg z)) (matNormTwoInfty_nonneg X)
  nlinarith [norm_nonneg u, (abs_le.mp hI).2, (abs_le.mp hII).1]

private lemma matFrobNorm_eq_norm_toLp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm A = ‖(WithLp.toLp 2 fun p : Fin m × Fin n ↦ A p.1 p.2 :
      EuclideanSpace ℝ (Fin m × Fin n))‖ := by
  have hsq : ‖(WithLp.toLp 2 fun p : Fin m × Fin n ↦ A p.1 p.2 :
      EuclideanSpace ℝ (Fin m × Fin n))‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; simp
  rw [matFrobNorm_def, ← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma matFrobNorm_sum_le {ι : Type*} {m n : ℕ} (s : Finset ι)
    (F : ι → Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm (∑ i ∈ s, F i) ≤ ∑ i ∈ s, matFrobNorm (F i) := by
  simp only [matFrobNorm_eq_norm_toLp]
  rw [show (WithLp.toLp 2 fun p : Fin m × Fin n ↦ (∑ i ∈ s, F i) p.1 p.2 :
      EuclideanSpace ℝ (Fin m × Fin n)) =
      ∑ i ∈ s, (WithLp.toLp 2 fun p : Fin m × Fin n ↦ F i p.1 p.2) by
    ext ⟨_, _⟩; simp [Matrix.sum_apply]]
  exact norm_sum_le s _

private lemma matFrobNorm_vecMulVec {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) :
    matFrobNorm (Matrix.vecMulVec x y) = ‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖ := by
  have h1 : matFrobNorm (Matrix.vecMulVec x y) ^ 2 =
      (‖WithLp.toLp 2 x‖ * ‖WithLp.toLp 2 y‖) ^ 2 := by
    rw [matFrobNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Matrix.vecMulVec_apply, Real.norm_eq_abs, sq_abs, mul_pow, ← Finset.mul_sum,
      ← Finset.sum_mul]
  nlinarith [matFrobNorm_nonneg (Matrix.vecMulVec x y),
    mul_nonneg (norm_nonneg (WithLp.toLp 2 x)) (norm_nonneg (WithLp.toLp 2 y))]

private lemma matFrobNorm_sq_eq_sum_tokenRow {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matFrobNorm A ^ 2 = ∑ i : Fin m, ‖tokenRow A i‖ ^ 2 := by
  rw [matFrobNorm_sq]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [EuclideanSpace.norm_sq_eq]; simp

private lemma sum_norm_tokenRow_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    ∑ i : Fin m, ‖tokenRow A i‖ ≤ Real.sqrt m * matFrobNorm A := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun _ ↦ (1 : ℝ)) fun i ↦ ‖tokenRow A i‖
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← matFrobNorm_sq_eq_sum_tokenRow] at hcs
  rw [show (m : ℝ) * matFrobNorm A ^ 2 = (Real.sqrt m * matFrobNorm A) ^ 2 by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]] at hcs
  nlinarith [Finset.sum_nonneg (s := Finset.univ) fun (i : Fin m) _ ↦ norm_nonneg (tokenRow A i),
    mul_nonneg (Real.sqrt_nonneg m) (matFrobNorm_nonneg A)]

/-- Frobenius-norm bound on $\nabla_{\mathbf{U}} \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\|\nabla_{\mathbf{U}} \Phi(\mathbf{X}; \boldsymbol{\theta})\|_F \le
\sqrt{T} \|\mathbf{X}\|_{2,\infty}$. -/
theorem matFrobNorm_projU_gradient_singleHeadAttn_le {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (θ : SingleHeadSpace T d) :
    matFrobNorm (projU (gradient (singleHeadAttn X) θ)) ≤ Real.sqrt T * matNormTwoInfty X := by
  rw [projU_gradient_singleHeadAttn]
  set G := X * projW θ * Xᵀ
  have hrow : ∀ t : Fin T, ‖tokenRow (rowSoftmax G * X) t‖ ≤ matNormTwoInfty X := fun t ↦ by
    rw [show tokenRow (rowSoftmax G * X) t = ∑ τ : Fin T, softmaxVec (G t) τ • tokenRow X τ by
      ext; simp [Matrix.mul_apply]]
    refine le_trans (norm_sum_le _ _) ?_
    have h1 : ∑ τ : Fin T, ‖softmaxVec (G t) τ • tokenRow X τ‖ ≤
        ∑ τ : Fin T, softmaxVec (G t) τ * matNormTwoInfty X := Finset.sum_le_sum fun τ _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (softmaxVec_nonneg (G t) τ)]
      exact mul_le_mul_of_nonneg_left (norm_tokenRow_le_matNormTwoInfty X τ)
        (softmaxVec_nonneg (G t) τ)
    rwa [← Finset.sum_mul, show ∑ τ : Fin T, softmaxVec (G t) τ = 1 by
      rw [softmaxVec_def, Finset.sum_softmax ⟨t, Finset.mem_univ t⟩ (G t)], one_mul] at h1
  have hsq : matFrobNorm (rowSoftmax G * X) ^ 2 ≤ (Real.sqrt T * matNormTwoInfty X) ^ 2 := by
    rw [matFrobNorm_sq_eq_sum_tokenRow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun t _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hrow t) 2
  nlinarith [matFrobNorm_nonneg (rowSoftmax G * X),
    mul_nonneg (Real.sqrt_nonneg T) (matNormTwoInfty_nonneg X)]

/-- Frobenius-norm bound on $\nabla_{\mathbf{W}} \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\|\nabla_{\mathbf{W}} \Phi(\mathbf{X}; \boldsymbol{\theta})\|_F \le
2 \|\mathbf{X}\|_{2,\infty}^2 \sum_{t=1}^T \|\mathbf{X} \mathbf{u}_t\|_\infty$. -/
theorem matFrobNorm_projW_gradient_singleHeadAttn_le {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (θ : SingleHeadSpace T d) :
    matFrobNorm (projW (gradient (singleHeadAttn X) θ)) ≤
      2 * matNormTwoInfty X ^ 2 * ∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t)) := by
  rw [projW_gradient_singleHeadAttn]; refine le_trans (matFrobNorm_sum_le _ _) ?_
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [matFrobNorm_vecMulVec, ← Matrix.mulVec_mulVec, ← tokenRow_def]
  linarith [mul_le_mul (norm_tokenRow_le_matNormTwoInfty X t)
    (norm_transpose_mul_softmaxJac_mulVec_le X ((X * (projW θ)ᵀ).mulVec (X t))
      (X.mulVec (projU θ t))) (norm_nonneg _) (matNormTwoInfty_nonneg X)]

/-- Euclidean-norm bound on $\nabla \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\|\nabla \Phi(\mathbf{X}; \boldsymbol{\theta})\| \le
2 \|\mathbf{X}\|_{2,\infty}^2 \sum_{t=1}^T \|\mathbf{X} \mathbf{u}_t\|_\infty +
\sqrt{T} \|\mathbf{X}\|_{2,\infty}$. -/
theorem norm_gradient_singleHeadAttn_le {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (θ : SingleHeadSpace T d) :
    ‖gradient (singleHeadAttn X) θ‖ ≤
      2 * matNormTwoInfty X ^ 2 * (∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t))) +
        Real.sqrt T * matNormTwoInfty X := by
  set g := gradient (singleHeadAttn X) θ
  have hsq : ‖g‖ ^ 2 = matFrobNorm (projU g) ^ 2 + matFrobNorm (projW g) ^ 2 := by
    conv_lhs => rw [← mkHeadParam_projU_projW g]; exact norm_sq_mkHeadParam (projU g) (projW g)
  have hnorm : ‖g‖ ≤ matFrobNorm (projW g) + matFrobNorm (projU g) := by
    nlinarith [norm_nonneg g, matFrobNorm_nonneg (projW g), matFrobNorm_nonneg (projU g),
      mul_nonneg (matFrobNorm_nonneg (projW g)) (matFrobNorm_nonneg (projU g))]
  exact le_trans hnorm (add_le_add (matFrobNorm_projW_gradient_singleHeadAttn_le X θ)
    (matFrobNorm_projU_gradient_singleHeadAttn_le X θ))

private lemma matFrobInner_sum_smul_vecMulVec {T d : ℕ} (c : Fin T → ℝ)
    (X : Matrix (Fin T) (Fin d) ℝ) (w : Fin T → Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ) :
    matFrobInner (∑ t : Fin T, c t • Matrix.vecMulVec (X t) (w t)) Q =
      ∑ t : Fin T, c t * ∑ i : Fin d, X t i * dotProduct (w t) (Q i) := by
  simp only [matFrobInner_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul, dotProduct, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_hessianOperator_singleHeadAttn_self {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ v : SingleHeadSpace T d) :
    ⟪TauCeti.hessianOperator (singleHeadAttn X) θ v, v⟫_ℝ =
      (∑ j : Fin d, ∑ t : Fin T, dotProduct (fun i ↦ projW v i j) (X t) *
        ∑ k : Fin d, X t k * dotProduct ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t))).mulVec
          (bilinearWDVec X θ (Pi.single j 1) t)) (projW v k)) +
      2 * ∑ j : Fin d, ∑ t : Fin T, projU v t j * ∑ i : Fin d, X t i *
        dotProduct ((Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X).mulVec
          (Pi.single j 1)) (projW v i) := by
  set P := projU v; set Q := projW v
  let M (t : Fin T) := Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t)) * X
  let wH (t : Fin T) (j : Fin d) :=
    (Xᵀ * softmaxJac ((X * (projW θ)ᵀ).mulVec (X t))).mulVec
      (bilinearWDVec X θ (Pi.single j 1) t)
  have hhess := (innerSLFlip ℝ v).hasFDerivAt.comp θ
    (contDiff_singleHeadAttn X).contDiffAt.hasFDerivAt_gradient
  have hdecomp : (fun θ' : SingleHeadSpace T d ↦ ⟪gradient (singleHeadAttn X) θ', v⟫_ℝ) =
      fun θ' ↦ (∑ j : Fin d, dotProduct (fun t ↦ P t j)
        ((projU (gradient (singleHeadAttn X) θ')).mulVec (Pi.single j 1))) +
      (∑ j : Fin d, dotProduct (fun i ↦ Q i j)
        ((projW (gradient (singleHeadAttn X) θ')).mulVec (Pi.single j 1))) := by
    ext θ'; conv_lhs =>
      rw [← mkHeadParam_projU_projW (gradient (singleHeadAttn X) θ'), ← mkHeadParam_projU_projW v]
    rw [inner_mkHeadParam]; congr 1
    · simp only [matFrobInner_def, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, P]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        mul_comm _ _
    · simp only [matFrobInner_def, dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Q]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
        mul_comm _ _
  have hG := (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_sum Finset.univ fun j _ ↦
    hasGradientAt_bilinear_projU_singleHeadAttn X (fun t ↦ P t j) (Pi.single j 1) θ)).fun_add
    (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_sum Finset.univ fun j _ ↦
      hasGradientAt_bilinear_projW_singleHeadAttn X (Pi.single j 1) (fun i ↦ Q i j) θ))
  rw [← hdecomp] at hG
  have heq := congr_arg (fun L : SingleHeadSpace T d →L[ℝ] ℝ ↦ L v) (hhess.unique hG)
  simp only [ContinuousLinearMap.comp_apply, add_apply, InnerProductSpace.toDual_apply_apply,
    sum_inner] at heq
  change ⟪TauCeti.hessianOperator (singleHeadAttn X) θ v, v⟫_ℝ = _ at heq
  have htermU : ∑ j : Fin d, ⟪mkHeadParam 0
      (∑ t : Fin T, P t j • Matrix.vecMulVec (X t) ((M t).mulVec (Pi.single j 1))), v⟫_ℝ =
      ∑ j : Fin d, ∑ t : Fin T, P t j * ∑ i : Fin d, X t i *
        dotProduct ((M t).mulVec (Pi.single j 1)) (Q i) :=
    Finset.sum_congr rfl fun j _ ↦ by
      conv_lhs => rw [← mkHeadParam_projU_projW v]
      rw [inner_mkHeadParam, show matFrobInner (0 : Matrix (Fin T) (Fin d) ℝ) (projU v) = 0 by
        simp [matFrobInner_def], zero_add]; exact matFrobInner_sum_smul_vecMulVec _ X _ Q
  have hsymM : ∀ t j l, ((M t).mulVec (Pi.single j 1)) l = ((M t).mulVec (Pi.single l 1)) j :=
    fun t j l ↦ by
      have htr : (M t)ᵀ = M t := by simp only [M, Matrix.transpose_mul, softmaxJac_transpose,
        Matrix.transpose_transpose, Matrix.mul_assoc]
      have h1 := congr_fun (congr_fun htr j) l; simp only [Matrix.transpose_apply] at h1
      simpa [Matrix.mulVec_single] using h1
  have htermW : ∑ j : Fin d, ⟪mkHeadParam
      (Matrix.of fun t l ↦ dotProduct (fun i ↦ Q i j) (X t) * ((M t).mulVec (Pi.single j 1)) l)
      (∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) • Matrix.vecMulVec (X t) (wH t j)), v⟫_ℝ =
      (∑ j : Fin d, ∑ t : Fin T, P t j * ∑ i : Fin d, X t i *
        dotProduct ((M t).mulVec (Pi.single j 1)) (Q i)) +
      ∑ j : Fin d, ∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) *
        ∑ k : Fin d, X t k * dotProduct (wH t j) (Q k) := by
    have hsplit : ∀ j : Fin d, ⟪mkHeadParam
        (Matrix.of fun t l ↦ dotProduct (fun i ↦ Q i j) (X t) * ((M t).mulVec (Pi.single j 1)) l)
        (∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) • Matrix.vecMulVec (X t) (wH t j)), v⟫_ℝ =
        (∑ t : Fin T, ∑ l : Fin d, dotProduct (fun i ↦ Q i j) (X t) *
          ((M t).mulVec (Pi.single j 1)) l * P t l) +
        ∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) *
          ∑ k : Fin d, X t k * dotProduct (wH t j) (Q k) := fun j ↦ by
      conv_lhs => rw [← mkHeadParam_projU_projW v]
      rw [inner_mkHeadParam]; congr 1
      · simp [matFrobInner_def, P]
      · exact matFrobInner_sum_smul_vecMulVec _ X _ Q
    rw [Finset.sum_congr rfl fun j _ ↦ hsplit j, Finset.sum_add_distrib]; congr 1
    simp only [dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by rw [hsymM t j l]; ring
  rw [heq, htermU, htermW]; ring

private lemma vecNormInfty_bilinearWDVec_single_le {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (θ : SingleHeadSpace T d) (t : Fin T) (j : Fin d) :
    vecNormInfty (bilinearWDVec X θ (Pi.single j 1) t) ≤
      3 * matNormOneInfty X * vecNormInfty (X.mulVec (projU θ t)) := by
  set gt := (X * (projW θ)ᵀ).mulVec (X t)
  set colj := X.mulVec (Pi.single j 1); set uXt := X.mulVec (projU θ t)
  have hcol : vecNormInfty colj ≤ matNormOneInfty X :=
    vecNormInfty_le_of_forall (matNormOneInfty_nonneg X) fun τ ↦ by
      simpa [colj, Matrix.mulVec_single] using abs_entry_le_matNormOneInfty X τ j
  refine vecNormInfty_le_of_forall (mul_nonneg (mul_nonneg (by norm_num) (matNormOneInfty_nonneg X))
    (vecNormInfty_nonneg uXt)) fun τ ↦ ?_
  have h1 : |((Matrix.diagonal colj).mulVec uXt) τ| ≤ matNormOneInfty X * vecNormInfty uXt := by
    simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, abs_mul]
    exact mul_le_mul (le_trans (abs_le_vecNormInfty colj τ) hcol) (abs_le_vecNormInfty uXt τ)
      (abs_nonneg _) (matNormOneInfty_nonneg X)
  have h2 : |dotProduct colj (softmaxVec gt) * uXt τ| ≤ matNormOneInfty X * vecNormInfty uXt := by
    rw [abs_mul]; exact mul_le_mul (le_trans (abs_dotProduct_softmaxVec_le colj gt) hcol)
      (abs_le_vecNormInfty uXt τ) (abs_nonneg _) (matNormOneInfty_nonneg X)
  have h3 : |dotProduct uXt (softmaxVec gt) * colj τ| ≤ vecNormInfty uXt * matNormOneInfty X := by
    rw [abs_mul]; exact mul_le_mul (abs_dotProduct_softmaxVec_le uXt gt)
      (le_trans (abs_le_vecNormInfty colj τ) hcol) (abs_nonneg _) (vecNormInfty_nonneg uXt)
  change |((Matrix.diagonal colj).mulVec uXt) τ - dotProduct colj (softmaxVec gt) * uXt τ -
    dotProduct uXt (softmaxVec gt) * colj τ| ≤ _
  linarith [abs_sub (((Matrix.diagonal colj).mulVec uXt) τ -
    dotProduct colj (softmaxVec gt) * uXt τ) (dotProduct uXt (softmaxVec gt) * colj τ),
    abs_sub (((Matrix.diagonal colj).mulVec uXt) τ) (dotProduct colj (softmaxVec gt) * uXt τ)]

private lemma abs_sum_entry_mul_dotProduct_le {T d : ℕ} (X : Matrix (Fin T) (Fin d) ℝ)
    (Q : Matrix (Fin d) (Fin d) ℝ) (t : Fin T) {w : Fin d → ℝ} {B : ℝ}
    (hB : ‖WithLp.toLp 2 w‖ ≤ B) :
    |∑ k : Fin d, X t k * dotProduct w (Q k)| ≤
      (matNormOneInfty X * B) * ∑ k : Fin d, ‖tokenRow Q k‖ := by
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, show dotProduct w (Q k) = ⟪WithLp.toLp 2 w, tokenRow Q k⟫_ℝ by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]]
  have hcs := le_trans (abs_real_inner_le_norm _ _)
    (mul_le_mul_of_nonneg_right hB (norm_nonneg (tokenRow Q k)))
  linarith [mul_le_mul (abs_entry_le_matNormOneInfty X t k) hcs (abs_nonneg _)
    (matNormOneInfty_nonneg X)]

/-- Spectral-norm bound on the Hessian operator $\nabla^2 \Phi(\mathbf{X}; \boldsymbol{\theta})$:
$\|\nabla^2 \Phi(\mathbf{X}; \boldsymbol{\theta})\| \le
6 d^2 \|\mathbf{X}\|_{2,\infty} \|\mathbf{X}\|_{1,\infty}^3 \sum_{t=1}^T
\|\mathbf{X} \mathbf{u}_t\|_\infty +
2 d \sqrt{T d} \|\mathbf{X}\|_{2,\infty} \|\mathbf{X}\|_{1,\infty}^2$. -/
theorem norm_hessianOperator_singleHeadAttn_le {T d : ℕ}
    (X : Matrix (Fin T) (Fin d) ℝ) (θ : SingleHeadSpace T d) :
    ‖TauCeti.hessianOperator (singleHeadAttn X) θ‖ ≤
      6 * (d : ℝ) ^ 2 * matNormTwoInfty X * matNormOneInfty X ^ 3 *
        (∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t))) +
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * matNormTwoInfty X *
        matNormOneInfty X ^ 2 := by
  have hSA := (contDiff_singleHeadAttn X).contDiffAt.isSelfAdjoint_hessianOperator (x := θ)
  have hsum_nn : 0 ≤ ∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t)) :=
    Finset.sum_nonneg fun _ _ ↦ vecNormInfty_nonneg _
  have h2 := matNormTwoInfty_nonneg X; have h1 := matNormOneInfty_nonneg X
  refine opNorm_le_of_isSelfAdjoint hSA (by positivity) fun v ↦ ?_
  rw [inner_hessianOperator_singleHeadAttn_self]
  set P := projU v; set Q := projW v
  let gt (t : Fin T) := (X * (projW θ)ᵀ).mulVec (X t)
  let w1 (t : Fin T) (j : Fin d) :=
    (Xᵀ * softmaxJac (gt t)).mulVec (bilinearWDVec X θ (Pi.single j 1) t)
  let w2 (t : Fin T) (j : Fin d) := (Xᵀ * softmaxJac (gt t) * X).mulVec (Pi.single j 1)
  have hv_sq : matFrobNorm P ^ 2 + matFrobNorm Q ^ 2 = ‖v‖ ^ 2 := by
    conv_rhs => rw [← mkHeadParam_projU_projW v]
    exact (norm_sq_mkHeadParam P Q).symm
  have hQ_sq : (∑ i : Fin d, ‖tokenRow Q i‖) ^ 2 ≤ (d : ℝ) * ‖v‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (sum_norm_tokenRow_le Q) 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)] at hs
    exact le_trans hs (mul_le_mul_of_nonneg_left (by nlinarith [matFrobNorm_nonneg P])
      (Nat.cast_nonneg d))
  have hPQ_prod : (∑ t : Fin T, ‖tokenRow P t‖) * (∑ i : Fin d, ‖tokenRow Q i‖) ≤
      Real.sqrt ((T : ℝ) * (d : ℝ)) * ‖v‖ ^ 2 / 2 := by
    have hm := mul_le_mul (sum_norm_tokenRow_le P) (sum_norm_tokenRow_le Q)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (matFrobNorm_nonneg P))
    rw [← mul_assoc, mul_comm (Real.sqrt T * matFrobNorm P), ← mul_assoc, mul_comm (Real.sqrt d),
      mul_assoc, ← Real.sqrt_mul (Nat.cast_nonneg T)] at hm
    nlinarith [sq_nonneg (matFrobNorm P - matFrobNorm Q), hv_sq,
      Real.sqrt_nonneg ((T : ℝ) * (d : ℝ))]
  have hterm1 : |∑ j : Fin d, ∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) *
      ∑ k : Fin d, X t k * dotProduct (w1 t j) (Q k)| ≤
      6 * (d : ℝ) ^ 2 * matNormTwoInfty X * matNormOneInfty X ^ 3 *
        (∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t))) * ‖v‖ ^ 2 := by
    have hj : ∀ j : Fin d, |∑ t : Fin T, dotProduct (fun i ↦ Q i j) (X t) *
        ∑ k : Fin d, X t k * dotProduct (w1 t j) (Q k)| ≤
        6 * matNormTwoInfty X * matNormOneInfty X ^ 3 *
          (∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t))) *
          (∑ i : Fin d, ‖tokenRow Q i‖) ^ 2 := fun j ↦ by
      have ht : ∀ t : Fin T, |dotProduct (fun i ↦ Q i j) (X t) *
          ∑ k : Fin d, X t k * dotProduct (w1 t j) (Q k)| ≤
          6 * matNormTwoInfty X * matNormOneInfty X ^ 3 * vecNormInfty (X.mulVec (projU θ t)) *
            (∑ i : Fin d, ‖tokenRow Q i‖) ^ 2 := fun t ↦ by
        rw [abs_mul]
        have hleft : |dotProduct (fun i ↦ Q i j) (X t)| ≤
            matNormOneInfty X * ∑ i : Fin d, ‖tokenRow Q i‖ := by
          rw [dotProduct, Finset.mul_sum]
          refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [abs_mul, mul_comm]; exact mul_le_mul (abs_entry_le_matNormOneInfty X t i)
            (abs_entry_le_norm_tokenRow Q i j) (abs_nonneg _) h1
        have hw : ‖WithLp.toLp 2 (w1 t j)‖ ≤
            6 * matNormTwoInfty X * matNormOneInfty X * vecNormInfty (X.mulVec (projU θ t)) := by
          linarith [norm_transpose_mul_softmaxJac_mulVec_le X (gt t)
              (bilinearWDVec X θ (Pi.single j 1) t),
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (vecNormInfty_bilinearWDVec_single_le X θ t j) (by norm_num : (0 : ℝ) ≤ 2)) h2]
        exact le_trans (mul_le_mul hleft (abs_sum_entry_mul_dotProduct_le X Q t hw) (abs_nonneg _)
          (mul_nonneg h1 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))) (le_of_eq (by ring))
      have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ ht t
      rw [← Finset.sum_mul, ← Finset.mul_sum] at hsum_t
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) hsum_t
    have hsum_j := le_trans (Finset.abs_sum_le_sum_abs _ Finset.univ)
      (Finset.sum_le_sum fun j _ ↦ hj j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_j
    linarith [mul_le_mul_of_nonneg_left hQ_sq (by positivity :
      0 ≤ 6 * (d : ℝ) * matNormTwoInfty X * matNormOneInfty X ^ 3 *
        (∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t))))]
  have hterm2 : |2 * ∑ j : Fin d, ∑ t : Fin T, P t j *
      ∑ i : Fin d, X t i * dotProduct (w2 t j) (Q i)| ≤
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * matNormTwoInfty X *
        matNormOneInfty X ^ 2 * ‖v‖ ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hj : ∀ j : Fin d, |∑ t : Fin T, P t j * ∑ i : Fin d, X t i * dotProduct (w2 t j) (Q i)| ≤
        2 * matNormTwoInfty X * matNormOneInfty X ^ 2 *
          ((∑ t : Fin T, ‖tokenRow P t‖) * (∑ i : Fin d, ‖tokenRow Q i‖)) := fun j ↦ by
      have hcol : vecNormInfty (X.mulVec (Pi.single j 1)) ≤ matNormOneInfty X :=
        vecNormInfty_le_of_forall h1 fun τ ↦ by
          simpa [Matrix.mulVec_single] using abs_entry_le_matNormOneInfty X τ j
      have ht : ∀ t : Fin T, |P t j * ∑ i : Fin d, X t i * dotProduct (w2 t j) (Q i)| ≤
          2 * matNormTwoInfty X * matNormOneInfty X ^ 2 *
            (‖tokenRow P t‖ * ∑ i : Fin d, ‖tokenRow Q i‖) := fun t ↦ by
        have hw : ‖WithLp.toLp 2 (w2 t j)‖ ≤ 2 * matNormOneInfty X * matNormTwoInfty X := by
          rw [show w2 t j = (Xᵀ * softmaxJac (gt t)).mulVec (X.mulVec (Pi.single j 1)) from
            (Matrix.mulVec_mulVec (Pi.single j 1) (Xᵀ * softmaxJac (gt t)) X).symm]
          linarith [norm_transpose_mul_softmaxJac_mulVec_le X (gt t) (X.mulVec (Pi.single j 1)),
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hcol (by norm_num : (0 : ℝ) ≤ 2)) h2]
        rw [abs_mul]; exact le_trans (mul_le_mul (abs_entry_le_norm_tokenRow P t j)
          (abs_sum_entry_mul_dotProduct_le X Q t hw) (abs_nonneg _) (norm_nonneg _))
          (le_of_eq (by ring))
      have hsum_t := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ ht t
      simp only [← mul_assoc] at hsum_t
      rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc] at hsum_t
      exact le_trans (Finset.abs_sum_le_sum_abs _ _) (by linarith)
    have hsum_j := le_trans (Finset.abs_sum_le_sum_abs _ Finset.univ)
      (Finset.sum_le_sum fun j _ ↦ hj j)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_j
    linarith [mul_le_mul_of_nonneg_left hPQ_prod
      (by positivity : 0 ≤ 2 * (d : ℝ) * matNormTwoInfty X * matNormOneInfty X ^ 2)]
  exact le_trans (abs_add_le _ _) (by linarith)

private lemma sum_vecNormInfty_mulVec_projU_le_of_bounded {T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : SingleHeadSpace T d) :
    ∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t)) ≤ R * Real.sqrt T * matFrobNorm (projU θ) := by
  have hX2 : matNormTwoInfty X ≤ R := matNormTwoInfty_le_of_forall (by linarith) hX
  have h1 : ∑ t : Fin T, vecNormInfty (X.mulVec (projU θ t)) ≤
      ∑ t : Fin T, R * ‖tokenRow (projU θ) t‖ := Finset.sum_le_sum fun t _ ↦ by
    have hv := vecNormInfty_mulVec_le X (projU θ t); rw [← tokenRow_def] at hv
    exact le_trans hv (mul_le_mul_of_nonneg_right hX2 (norm_nonneg _))
  rw [← Finset.mul_sum] at h1
  linarith [mul_le_mul_of_nonneg_left (sum_norm_tokenRow_le (projU θ)) (by linarith : 0 ≤ R)]

/-- Bounded-token specialization of the single-head gradient norm bound:
$\|\nabla \Phi(\mathbf{X}; \boldsymbol{\theta})\| \le \sqrt{T} R (2 R^2 \|\mathbf{U}\|_F + 1)$. -/
theorem norm_gradient_singleHeadAttn_le_of_bounded {T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : SingleHeadSpace T d) :
    ‖gradient (singleHeadAttn X) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * matFrobNorm (projU θ) + 1) := by
  have hX2 : matNormTwoInfty X ≤ R := matNormTwoInfty_le_of_forall (by linarith) hX
  have h1 := mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (matNormTwoInfty_nonneg X) hX2 2)
      (by norm_num : (0 : ℝ) ≤ 2)) (sum_vecNormInfty_mulVec_projU_le_of_bounded hR hX θ)
    (Finset.sum_nonneg fun _ _ ↦ vecNormInfty_nonneg _) (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hX2 (Real.sqrt_nonneg T)
  exact le_trans (norm_gradient_singleHeadAttn_le X θ) (by linarith)

/-- Wrapper for `norm_gradient_singleHeadAttn_le_of_bounded` under `IsBoundedTokenPair R X y`. -/
theorem norm_gradient_singleHeadAttn_le_of_isBoundedTokenPair {T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : SingleHeadSpace T d) :
    ‖gradient (singleHeadAttn X) θ‖ ≤
      Real.sqrt T * R * (2 * R ^ 2 * matFrobNorm (projU θ) + 1) := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_gradient_singleHeadAttn_le_of_bounded hXY.2.1 hXY.2.2 θ

/-- Bounded-token specialization of the single-head Hessian spectral-norm bound:
$\|\nabla^2 \Phi(\mathbf{X}; \boldsymbol{\theta})\| \le
2 d \sqrt{T d} R^3 (3 \sqrt{d} R^2 \|\mathbf{U}\|_F + 1)$. -/
theorem norm_hessianOperator_singleHeadAttn_le_of_bounded {T d : ℕ} {R : ℝ} (hR : 1 ≤ R)
    {X : Matrix (Fin T) (Fin d) ℝ} (hX : ∀ t : Fin T, ‖tokenRow X t‖ ≤ R)
    (θ : SingleHeadSpace T d) :
    ‖TauCeti.hessianOperator (singleHeadAttn X) θ‖ ≤
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * matFrobNorm (projU θ) + 1) := by
  have hR0 : 0 ≤ R := by linarith
  have hX2 : matNormTwoInfty X ≤ R := matNormTwoInfty_le_of_forall hR0 hX
  have hX1 : matNormOneInfty X ≤ R := le_trans (matNormOneInfty_le_matNormTwoInfty X) hX2
  have hprod1 := mul_le_mul hX2 (pow_le_pow_left₀ (matNormOneInfty_nonneg X) hX1 3)
    (pow_nonneg (matNormOneInfty_nonneg X) 3) hR0
  have hprod2 := mul_le_mul hX2 (pow_le_pow_left₀ (matNormOneInfty_nonneg X) hX1 2)
    (pow_nonneg (matNormOneInfty_nonneg X) 2) hR0
  have ha : 6 * (d : ℝ) ^ 2 * matNormTwoInfty X * matNormOneInfty X ^ 3 ≤
      6 * (d : ℝ) ^ 2 * R ^ 4 := by
    linarith [mul_le_mul_of_nonneg_left hprod1 (by positivity : 0 ≤ 6 * (d : ℝ) ^ 2)]
  have hterm1 := mul_le_mul ha (sum_vecNormInfty_mulVec_projU_le_of_bounded hR hX θ)
    (Finset.sum_nonneg fun _ _ ↦ vecNormInfty_nonneg _) (by positivity)
  have hterm2 : 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * matNormTwoInfty X *
      matNormOneInfty X ^ 2 ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 := by
    linarith [mul_le_mul_of_nonneg_left hprod2
      (by positivity : 0 ≤ 2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)))]
  have hsqrt_id : Real.sqrt ((T : ℝ) * (d : ℝ)) * Real.sqrt d = Real.sqrt T * (d : ℝ) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg T), mul_assoc, ← sq, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs_eq : 6 * (d : ℝ) ^ 2 * R ^ 4 * (R * Real.sqrt T * matFrobNorm (projU θ)) +
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 =
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * matFrobNorm (projU θ) + 1) := by
    linear_combination 6 * (d : ℝ) * R ^ 5 * matFrobNorm (projU θ) * hsqrt_id.symm
  exact le_trans (norm_hessianOperator_singleHeadAttn_le X θ)
    (le_trans (add_le_add hterm1 hterm2) (le_of_eq hrhs_eq))

/-- Wrapper for `norm_hessianOperator_singleHeadAttn_le_of_bounded` under
`IsBoundedTokenPair R X y`. -/
theorem norm_hessianOperator_singleHeadAttn_le_of_isBoundedTokenPair {T d : ℕ} {R y : ℝ}
    {X : Matrix (Fin T) (Fin d) ℝ} (hXY : IsBoundedTokenPair R X y)
    (θ : SingleHeadSpace T d) :
    ‖TauCeti.hessianOperator (singleHeadAttn X) θ‖ ≤
      2 * (d : ℝ) * Real.sqrt ((T : ℝ) * (d : ℝ)) * R ^ 3 *
        (3 * Real.sqrt d * R ^ 2 * matFrobNorm (projU θ) + 1) := by
  rw [isBoundedTokenPair_iff] at hXY
  exact norm_hessianOperator_singleHeadAttn_le_of_bounded hXY.2.1 hXY.2.2 θ

end Papers.arxiv_2310_12680
