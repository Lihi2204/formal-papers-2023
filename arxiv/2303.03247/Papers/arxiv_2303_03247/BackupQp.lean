module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas G. Molnar, Aaron D. Ames,
   "Safety-Critical Control with Bounded Inputs via Reduced Order Models", arXiv:2303.03247
   (v1), https://arxiv.org/abs/2303.03247v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03247.BackupOptimization
public import Papers.arxiv_2303_03247.Unicycle
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Quadratic Program Well-Posedness for Backup CBF Controllers

Formalization of existence and uniqueness of optimal controls for the CBF and backup CBF
quadratic programs from Tamas G. Molnar and Aaron D. Ames, *Safety-Critical Control with
Bounded Inputs via Reduced Order Models* (`arXiv:2303.03247v1`), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Closedness of feasible sets**: closedness of the feasible sets for `(eq:QP)`, `(eq:backupOP)`,
   `(eq:backupOPdiscretized)`, and `(eq:backupOProbust)` whenever $\mathcal{U}$ is closed.
2. **Positive-definite quadratic forms**: continuity, coercivity, exact affine-combination
   identity, and strict convexity of `quadFormNormSq`, `cbfQpObjective`, and
   `robustBackupOpObjective`.
3. **Existence and uniqueness of minimizers**: `existsUnique_isMinOn_*` for `(eq:QP)`,
   `(eq:backupOP)`, `(eq:backupOPdiscretized)`, and `(eq:backupOProbust)`.
4. **Table 1 unicycle weight matrix witness**: positive definiteness of
   $\Gamma = \mathrm{diag}\{1, 0.25\}$ (`unicycleQpWeightMatrix`,
   `posDef_unicycleQpWeightMatrix`) and unique solvability on the Table 1 unicycle parameters
   (`existsUnique_robustBackupOp_tabParams_witness`).
-/

public section

open Metric Set
open scoped Matrix

namespace Papers.arxiv_2303_03247

section FeasibleSetClosedness

variable {n m : ℕ}

private lemma continuous_controlAffineRhs_input
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ controlAffineRhs f g x u) := by
  simp only [controlAffineRhs_def]
  exact continuous_const.add
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ))))

private lemma continuous_hDot_input
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ hDot h f g x u) :=
  (fderiv ℝ h x).continuous.comp (continuous_controlAffineRhs_input f g x)

private lemma continuous_composedHDot_input
    (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (fun u : EuclideanSpace ℝ (Fin m) ↦ composedHDot h f g φ_b θ x u) :=
  (fderiv ℝ (fun y ↦ h (φ_b θ y)) x).continuous.comp (continuous_controlAffineRhs_input f g x)

/-- Closedness of the CBF quadratic program feasible set `(eq:QP)` whenever $\mathcal{U}$ is
closed. -/
theorem isClosed_cbfQpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsClosed U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ)
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (cbfQpFeasibleSet U f g h α x) := by
  rw [show cbfQpFeasibleSet U f g h α x =
      U ∩ (fun u ↦ hDot h f g x u) ⁻¹' Ici (-(α (h x))) by
    ext u; simp [mem_cbfQpFeasibleSet_iff]]
  exact hU.inter (isClosed_Ici.preimage (continuous_hDot_input h f g x))

/-- Closedness of the continuous-time backup CBF feasible set `(eq:backupOP)` whenever
$\mathcal{U}$ is closed. -/
theorem isClosed_backupOpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsClosed U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (backupOpFeasibleSet U f g h h_b φ_b α α_b T x) := by
  rw [show backupOpFeasibleSet U f g h h_b φ_b α α_b T x =
      U ∩
        ((⋂ θ ∈ Icc (0 : ℝ) T,
            (fun u ↦ composedHDot h f g φ_b θ x u) ⁻¹' Ici (-(α (h (φ_b θ x))))) ∩
          (fun u ↦ composedHDot h_b f g φ_b T x u) ⁻¹' Ici (-(α_b (h_b (φ_b T x))))) by
    ext u; simp [mem_backupOpFeasibleSet_iff]]
  exact hU.inter
    ((isClosed_biInter fun θ _ ↦
        isClosed_Ici.preimage (continuous_composedHDot_input h f g φ_b θ x)).inter
      (isClosed_Ici.preimage (continuous_composedHDot_input h_b f g φ_b T x)))

/-- Closedness of the time-discretized backup CBF feasible set `(eq:backupOPdiscretized)`
whenever $\mathcal{U}$ is closed. -/
theorem isClosed_backupOpDiscretizedFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsClosed U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x) := by
  rw [show backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x =
      U ∩
        ((⋂ i : Fin (N_c + 1),
            (fun u ↦ composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x u) ⁻¹'
              Ici (-(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))))) ∩
          (fun u ↦ composedHDot h_b f g φ_b T x u) ⁻¹' Ici (-(α_b (h_b (φ_b T x))))) by
    ext u; simp [mem_backupOpDiscretizedFeasibleSet_iff]]
  exact hU.inter
    ((isClosed_iInter fun i : Fin (N_c + 1) ↦
        isClosed_Ici.preimage
          (continuous_composedHDot_input h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x)).inter
      (isClosed_Ici.preimage (continuous_composedHDot_input h_b f g φ_b T x)))

/-- Closedness of the slack-relaxed robust backup QP feasible set `(eq:backupOProbust)` whenever
$\mathcal{U}$ is closed. -/
theorem isClosed_robustBackupOpFeasibleSet
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU : IsClosed U)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (N_c : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    IsClosed (robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x) := by
  let W := EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ
  rw [show robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x =
      (Prod.fst ⁻¹' U : Set W) ∩
        (⋂ i : Fin (N_c + 1), (fun w : W ↦ w.2.1 i) ⁻¹' Ici 0) ∩
        ((fun w : W ↦ w.2.2) ⁻¹' Ici 0) ∩
        (⋂ i : Fin (N_c + 1), {w : W |
          -(α (h (φ_b ((i : ℝ) * T / (N_c : ℝ)) x))) +
              σ * ‖fderiv ℝ (fun y ↦ h (φ_b ((i : ℝ) * T / (N_c : ℝ)) y)) x‖ ^ 2 - w.2.1 i ≤
            composedHDot h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x w.1}) ∩
        {w : W | -(α_b (h_b (φ_b T x))) +
            σ_b * ‖fderiv ℝ (fun y ↦ h_b (φ_b T y)) x‖ ^ 2 - w.2.2 ≤
          composedHDot h_b f g φ_b T x w.1} by
    ext w
    simp only [W, mem_robustBackupOpFeasibleSet_iff, mem_inter_iff, mem_preimage, mem_iInter,
      mem_Ici, mem_ofPred_eq]
    tauto]
  refine ((((hU.preimage continuous_fst).inter ?_).inter ?_).inter ?_).inter ?_
  · exact isClosed_iInter fun i ↦
      isClosed_Ici.preimage ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
  · exact isClosed_Ici.preimage (continuous_snd.comp continuous_snd)
  · exact isClosed_iInter fun i ↦ isClosed_le
      (continuous_const.sub ((continuous_apply i).comp (continuous_fst.comp continuous_snd)))
      ((continuous_composedHDot_input h f g φ_b ((i : ℝ) * T / (N_c : ℝ)) x).comp continuous_fst)
  · exact isClosed_le (continuous_const.sub (continuous_snd.comp continuous_snd))
      ((continuous_composedHDot_input h_b f g φ_b T x).comp continuous_fst)

end FeasibleSetClosedness

section QuadraticForms

variable {n m : ℕ}

/-- Continuity of the weighted quadratic norm squared $u \mapsto u^\top \Gamma u$. -/
theorem continuous_quadFormNormSq (Γ : Matrix (Fin m) (Fin m) ℝ) :
    Continuous (quadFormNormSq Γ) := by
  change Continuous fun u : EuclideanSpace ℝ (Fin m) ↦ dotProduct u.ofLp (Γ *ᵥ u.ofLp)
  exact (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).dotProduct
    (continuous_const.matrix_mulVec (PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)))

private lemma quadFormNormSq_smul (Γ : Matrix (Fin m) (Fin m) ℝ)
    (r : ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadFormNormSq Γ (r • u) = r ^ 2 * quadFormNormSq Γ u := by
  simp only [quadFormNormSq_apply, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  ring

private lemma mem_unitSphere_smul {u : EuclideanSpace ℝ (Fin m)} (hu : ‖u‖ ≠ 0) :
    ‖u‖⁻¹ • u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ hu

private lemma pos_quadFormNormSq_of_ne_zero {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {u : EuclideanSpace ℝ (Fin m)} (hu : u ≠ 0) : 0 < quadFormNormSq Γ u := by
  have hu_ofLp : u.ofLp ≠ 0 := fun h0 ↦ hu (WithLp.ofLp_injective 2 h0)
  simpa [quadFormNormSq_apply] using hΓ.dotProduct_mulVec_pos hu_ofLp

/-- Coercivity of $u \mapsto u^\top \Gamma u$ when $\Gamma \succ 0$: there exists $c > 0$ such
that $c \|u\|^2 \le u^\top \Gamma u$ for all $u \in \mathbb{R}^m$. -/
theorem exists_pos_coercive_quadFormNormSq
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) :
    ∃ c > (0 : ℝ), ∀ u : EuclideanSpace ℝ (Fin m), c * ‖u‖ ^ 2 ≤ quadFormNormSq Γ u := by
  rcases subsingleton_or_nontrivial (EuclideanSpace ℝ (Fin m)) with hsub | hnt
  · refine ⟨1, one_pos, fun u ↦ ?_⟩
    rw [Subsingleton.elim u 0]
    simp [quadFormNormSq_apply]
  · obtain ⟨x₀, hx₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
    have hne_sph : (Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1).Nonempty :=
      ⟨‖x₀‖⁻¹ • x₀, mem_unitSphere_smul (norm_ne_zero_iff.mpr hx₀)⟩
    obtain ⟨v, hv_mem, hv_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ (Fin m)) 1).exists_isMinOn
      hne_sph (continuous_quadFormNormSq Γ).continuousOn
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have hv_norm : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv_mem
      simp [h0] at hv_norm
    refine ⟨quadFormNormSq Γ v, pos_quadFormNormSq_of_ne_zero hΓ hv_ne, fun u ↦ ?_⟩
    by_cases hu : u = 0
    · subst hu; simp [quadFormNormSq_apply]
    · have hu_norm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hc_le : quadFormNormSq Γ v ≤ quadFormNormSq Γ (‖u‖⁻¹ • u) :=
        hv_min (mem_unitSphere_smul hu_norm)
      have hu_eq : u = ‖u‖ • (‖u‖⁻¹ • u) := by
        rw [smul_smul, mul_inv_cancel₀ hu_norm, one_smul]
      conv_rhs => rw [hu_eq, quadFormNormSq_smul]
      nlinarith [sq_nonneg ‖u‖]

private lemma dotProduct_mulVec_symm {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (x y : Fin m → ℝ) : dotProduct x (Γ *ᵥ y) = dotProduct y (Γ *ᵥ x) := by
  have hT : Γᵀ = Γ := by
    have hh := hΓ.isHermitian.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hh
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]

/-- Exact affine-combination identity for symmetric positive-definite quadratic forms
$\|a u + b v\|_\Gamma^2 + a b \|u - v\|_\Gamma^2 = a \|u\|_\Gamma^2 + b \|v\|_\Gamma^2$
whenever $a + b = 1$. -/
theorem quadFormNormSq_convex_comb
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (u v : EuclideanSpace ℝ (Fin m)) {a b : ℝ} (hab : a + b = 1) :
    quadFormNormSq Γ (a • u + b • v) + a * b * quadFormNormSq Γ (u - v) =
      a * quadFormNormSq Γ u + b * quadFormNormSq Γ v := by
  have hsymm : dotProduct u.ofLp (Γ *ᵥ v.ofLp) = dotProduct v.ofLp (Γ *ᵥ u.ofLp) :=
    dotProduct_mulVec_symm hΓ u.ofLp v.ofLp
  have ha : a ^ 2 + a * b = a := by linear_combination a * hab
  have hb : b ^ 2 + a * b = b := by linear_combination b * hab
  simp only [quadFormNormSq_apply, WithLp.ofLp_add, WithLp.ofLp_sub, WithLp.ofLp_smul,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_add, dotProduct_sub,
    add_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
  linear_combination (dotProduct u.ofLp (Γ *ᵥ u.ofLp)) * ha +
    (dotProduct v.ofLp (Γ *ᵥ v.ofLp)) * hb

/-- Strict convexity of $u \mapsto u^\top \Gamma u$ on $\mathbb{R}^m$ when $\Gamma \succ 0$. -/
theorem strictConvexOn_quadFormNormSq
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) :
    StrictConvexOn ℝ Set.univ (quadFormNormSq Γ) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hcomb := quadFormNormSq_convex_comb hΓ u v hab
  have hrem_pos : 0 < a * b * quadFormNormSq Γ (u - v) :=
    mul_pos (mul_pos ha hb) (pos_quadFormNormSq_of_ne_zero hΓ (sub_ne_zero.mpr huv))
  simp only [smul_eq_mul]
  linarith

/-- Strict convexity of the CBF QP objective $u \mapsto \|u - k_{\rm d}(x)\|_{\Gamma}^2$ on
$\mathbb{R}^m$ when $\Gamma \succ 0$. -/
theorem strictConvexOn_cbfQpObjective
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (cbfQpObjective Γ k_d x) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hshift : (a • u + b • v) - k_d x = a • (u - k_d x) + b • (v - k_d x) := by
    have hk : k_d x = a • k_d x + b • k_d x := by rw [← add_smul, hab, one_smul]
    conv_lhs => rw [hk]
    module
  have hcomb := quadFormNormSq_convex_comb hΓ (u - k_d x) (v - k_d x) hab
  rw [← hshift, show (u - k_d x) - (v - k_d x) = u - v by abel] at hcomb
  have hrem_pos : 0 < a * b * quadFormNormSq Γ (u - v) :=
    mul_pos (mul_pos ha hb) (pos_quadFormNormSq_of_ne_zero hΓ (sub_ne_zero.mpr huv))
  simp only [cbfQpObjective_apply, smul_eq_mul]
  linarith

private lemma real_sq_convex_comb {a b : ℝ} (hab : a + b = 1) (r₁ r₂ : ℝ) :
    (a * r₁ + b * r₂) ^ 2 + a * b * (r₁ - r₂) ^ 2 = a * r₁ ^ 2 + b * r₂ ^ 2 := by
  have ha' : a ^ 2 + a * b = a := by linear_combination a * hab
  have hb' : b ^ 2 + a * b = b := by linear_combination b * hab
  linear_combination r₁ ^ 2 * ha' + r₂ ^ 2 * hb'

/-- Strict convexity of the slack-augmented robust backup QP objective
$(u, \delta, \delta_{\rm b}) \mapsto \|u - k_{\rm d}(x)\|_{\Gamma}^2 + \sum_i p_i \delta_i^2
+ p_{\rm b} \delta_{\rm b}^2$ when $\Gamma \succ 0$, $p_i > 0$, and $p_{\rm b} > 0$. -/
theorem strictConvexOn_robustBackupOpObjective
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} {p : Fin (N_c + 1) → ℝ} {p_b : ℝ}
    (hp : ∀ i : Fin (N_c + 1), 0 < p i) (hpb : 0 < p_b)
    (x : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (robustBackupOpObjective Γ k_d p p_b x) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ hw a b ha hb hab ↦ ?_⟩
  have hsc := strictConvexOn_cbfQpObjective hΓ k_d x
  have h1_le : cbfQpObjective Γ k_d x (a • w₁.1 + b • w₂.1) ≤
      a * cbfQpObjective Γ k_d x w₁.1 + b * cbfQpObjective Γ k_d x w₂.1 := by
    simpa only [smul_eq_mul] using hsc.convexOn.2 trivial trivial ha.le hb.le hab
  have hsq_le : ∀ {c r₁ r₂ : ℝ}, 0 < c →
      c * (a * r₁ + b * r₂) ^ 2 ≤ a * (c * r₁ ^ 2) + b * (c * r₂ ^ 2) := fun {c r₁ r₂} hc ↦ by
    have hid : c * (a * r₁ + b * r₂) ^ 2 + a * b * (c * (r₁ - r₂) ^ 2) =
        a * (c * r₁ ^ 2) + b * (c * r₂ ^ 2) := by
      linear_combination c * real_sq_convex_comb hab r₁ r₂
    have hrem : 0 ≤ a * b * (c * (r₁ - r₂) ^ 2) :=
      mul_nonneg (mul_nonneg ha.le hb.le) (mul_nonneg hc.le (sq_nonneg _))
    linarith
  have hsq_lt : ∀ {c r₁ r₂ : ℝ}, 0 < c → r₁ ≠ r₂ →
      c * (a * r₁ + b * r₂) ^ 2 < a * (c * r₁ ^ 2) + b * (c * r₂ ^ 2) :=
    fun {c r₁ r₂} hc hr ↦ by
      have hid : c * (a * r₁ + b * r₂) ^ 2 + a * b * (c * (r₁ - r₂) ^ 2) =
          a * (c * r₁ ^ 2) + b * (c * r₂ ^ 2) := by
        linear_combination c * real_sq_convex_comb hab r₁ r₂
      have hrem : 0 < a * b * (c * (r₁ - r₂) ^ 2) :=
        mul_pos (mul_pos ha hb) (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr hr)))
      linarith
  have h2_le : ∑ i : Fin (N_c + 1), p i * (a * w₁.2.1 i + b * w₂.2.1 i) ^ 2 ≤
      a * (∑ i : Fin (N_c + 1), p i * w₁.2.1 i ^ 2) +
        b * (∑ i : Fin (N_c + 1), p i * w₂.2.1 i ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hsq_le (hp i)
  have h3_le : p_b * (a * w₁.2.2 + b * w₂.2.2) ^ 2 ≤
      a * (p_b * w₁.2.2 ^ 2) + b * (p_b * w₂.2.2 ^ 2) := hsq_le hpb
  simp only [robustBackupOpObjective_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h1 : w₁.1 ≠ w₂.1
  · have h1_lt : cbfQpObjective Γ k_d x (a • w₁.1 + b • w₂.1) <
        a * cbfQpObjective Γ k_d x w₁.1 + b * cbfQpObjective Γ k_d x w₂.1 := by
      simpa only [smul_eq_mul] using hsc.2 trivial trivial h1 ha hb hab
    linarith
  · by_cases h2 : w₁.2.1 ≠ w₂.2.1
    · obtain ⟨i₀, hi₀⟩ := not_forall.mp fun h_all ↦ h2 (funext h_all)
      have h2_lt : ∑ i : Fin (N_c + 1), p i * (a * w₁.2.1 i + b * w₂.2.1 i) ^ 2 <
          a * (∑ i : Fin (N_c + 1), p i * w₁.2.1 i ^ 2) +
            b * (∑ i : Fin (N_c + 1), p i * w₂.2.1 i ^ 2) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_lt_sum (fun i _ ↦ hsq_le (hp i))
          ⟨i₀, Finset.mem_univ i₀, hsq_lt (hp i₀) hi₀⟩
      linarith
    · have h3 : w₁.2.2 ≠ w₂.2.2 := fun h3eq ↦ hw (by
        ext
        · exact congr_fun (congr_arg WithLp.ofLp (not_ne_iff.mp h1)) _
        · exact congr_fun (not_ne_iff.mp h2) _
        · exact h3eq)
      have h3_lt := hsq_lt hpb h3
      linarith

end QuadraticForms

section MinimizerExistenceUniqueness

variable {n m : ℕ}

private lemma existsUnique_isMinOn_of_coercive_strictConvexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} {obj : E → ℝ}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    (hobj_cont : Continuous obj) (hobj_sc : StrictConvexOn ℝ Set.univ obj)
    (hobj_coercive : ∀ R : ℝ, ∃ M : ℝ, ∀ w : E, obj w ≤ R → ‖w‖ ≤ M) :
    ∃! w ∈ S, IsMinOn obj S w := by
  obtain ⟨w₀, hw₀⟩ := hS_ne
  let K : Set E := {w ∈ S | obj w ≤ obj w₀}
  have hK_closed : IsClosed K :=
    (show K = S ∩ obj ⁻¹' Iic (obj w₀) from rfl) ▸ hS_closed.inter (isClosed_Iic.preimage hobj_cont)
  have hK_bdd : Bornology.IsBounded K := by
    obtain ⟨M, hM⟩ := hobj_coercive (obj w₀)
    exact (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨M, fun w hw ↦ mem_closedBall_zero_iff.mpr (hM w hw.2)⟩
  obtain ⟨wStar, hwStar_K, hwStar_minK⟩ :=
    (Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd).exists_isMinOn
      ⟨w₀, hw₀, le_rfl⟩ hobj_cont.continuousOn
  have hwStar_minS : IsMinOn obj S wStar := fun w hwS ↦ by
    by_cases hw_le : obj w ≤ obj w₀
    · exact hwStar_minK ⟨hwS, hw_le⟩
    · exact (hwStar_minK ⟨hw₀, le_rfl⟩).trans (lt_of_not_ge hw_le).le
  refine ⟨wStar, ⟨hwStar_K.1, hwStar_minS⟩, fun w₁ ⟨hw₁_S, hw₁_minS⟩ ↦ ?_⟩
  by_contra hne
  have hmid_S : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • wStar ∈ S :=
    hS_conv hw₁_S hwStar_K.1 (by norm_num) (by norm_num) (by norm_num)
  have heq_val : obj w₁ = obj wStar := le_antisymm (hw₁_minS hwStar_K.1) (hwStar_minS hw₁_S)
  have hlt := hobj_sc.2 trivial trivial hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmin_mid : obj wStar ≤ obj ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • wStar) := hwStar_minS hmid_S
  simp only [smul_eq_mul] at hlt
  linarith

private lemma norm_le_sqrt_of_mul_sq_le {c R r : ℝ} (hc : 0 < c) (h : c * r ^ 2 ≤ R) :
    |r| ≤ Real.sqrt (max 0 (R / c)) :=
  Real.le_sqrt_of_sq_le
    (by rw [sq_abs]; exact le_max_of_le_right ((le_div_iff₀ hc).mpr (by linarith)))

private lemma continuous_cbfQpObjective (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (cbfQpObjective Γ k_d x) :=
  (continuous_quadFormNormSq Γ).comp (continuous_id.sub continuous_const)

private lemma coercive_cbfQpObjective {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ u : EuclideanSpace ℝ (Fin m), cbfQpObjective Γ k_d x u ≤ R → ‖u‖ ≤ M := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_coercive_quadFormNormSq hΓ
  intro R
  refine ⟨Real.sqrt (max 0 (R / c)) + ‖k_d x‖, fun u hu ↦ ?_⟩
  have h3 : ‖u - k_d x‖ ≤ Real.sqrt (max 0 (R / c)) := by
    simpa only [abs_norm] using norm_le_sqrt_of_mul_sq_le hc ((hcoerc (u - k_d x)).trans hu)
  calc ‖u‖ = ‖(u - k_d x) + k_d x‖ := by rw [sub_add_cancel]
    _ ≤ ‖u - k_d x‖ + ‖k_d x‖ := norm_add_le _ _
    _ ≤ Real.sqrt (max 0 (R / c)) + ‖k_d x‖ := by gcongr

private lemma continuous_robustBackupOpObjective (Γ : Matrix (Fin m) (Fin m) ℝ)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} (p : Fin (N_c + 1) → ℝ) (p_b : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (robustBackupOpObjective Γ k_d p p_b x) := by
  change Continuous fun w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ ↦
    cbfQpObjective Γ k_d x w.1 + (∑ i : Fin (N_c + 1), p i * (w.2.1 i) ^ 2) + p_b * w.2.2 ^ 2
  refine (((continuous_cbfQpObjective Γ k_d x).comp continuous_fst).add ?_).add ?_
  · exact continuous_finsetSum Finset.univ fun i _ ↦
      continuous_const.mul (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow 2)
  · exact continuous_const.mul ((continuous_snd.comp continuous_snd).pow 2)

private lemma coercive_robustBackupOpObjective {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} {p : Fin (N_c + 1) → ℝ} {p_b : ℝ}
    (hp : ∀ i : Fin (N_c + 1), 0 < p i) (hpb : 0 < p_b) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ R : ℝ, ∃ M : ℝ, ∀ w : EuclideanSpace ℝ (Fin m) × (Fin (N_c + 1) → ℝ) × ℝ,
      robustBackupOpObjective Γ k_d p p_b x w ≤ R → ‖w‖ ≤ M := by
  obtain ⟨c, hc, hcoerc⟩ := exists_pos_coercive_quadFormNormSq hΓ
  intro R
  let M₁ := Real.sqrt (max 0 (R / c)) + ‖k_d x‖
  let M₂ := ∑ i : Fin (N_c + 1), Real.sqrt (max 0 (R / p i))
  let M₃ := Real.sqrt (max 0 (R / p_b))
  refine ⟨max M₁ (max M₂ M₃), fun w hw ↦ ?_⟩
  rw [robustBackupOpObjective_apply] at hw
  have hq_nn : 0 ≤ cbfQpObjective Γ k_d x w.1 :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hcoerc (w.1 - k_d x))
  have hs_nn : 0 ≤ ∑ i : Fin (N_c + 1), p i * (w.2.1 i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp i).le (sq_nonneg _)
  have hb_nn : 0 ≤ p_b * w.2.2 ^ 2 := mul_nonneg hpb.le (sq_nonneg _)
  have hw1 : ‖w.1‖ ≤ M₁ := by
    have hq_le : quadFormNormSq Γ (w.1 - k_d x) ≤ R := by
      simpa only [cbfQpObjective_apply] using show cbfQpObjective Γ k_d x w.1 ≤ R by linarith
    have h3 : ‖w.1 - k_d x‖ ≤ Real.sqrt (max 0 (R / c)) := by
      simpa only [abs_norm] using norm_le_sqrt_of_mul_sq_le hc ((hcoerc (w.1 - k_d x)).trans hq_le)
    calc ‖w.1‖ = ‖(w.1 - k_d x) + k_d x‖ := by rw [sub_add_cancel]
      _ ≤ ‖w.1 - k_d x‖ + ‖k_d x‖ := norm_add_le _ _
      _ ≤ M₁ := by dsimp [M₁]; gcongr
  have hw21 : ‖w.2.1‖ ≤ M₂ := by
    rw [pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)]
    intro i
    have hsingle := Finset.single_le_sum
      (fun j _ ↦ mul_nonneg (hp j).le (sq_nonneg (w.2.1 j))) (Finset.mem_univ i)
    have hi_le : ‖w.2.1 i‖ ≤ Real.sqrt (max 0 (R / p i)) := by
      rw [Real.norm_eq_abs]; exact norm_le_sqrt_of_mul_sq_le (hp i) (by linarith)
    exact hi_le.trans (Finset.single_le_sum (fun j _ ↦ Real.sqrt_nonneg (max 0 (R / p j)))
      (Finset.mem_univ i))
  have hw22 : ‖w.2.2‖ ≤ M₃ := by
    rw [Real.norm_eq_abs]; exact norm_le_sqrt_of_mul_sq_le hpb (by linarith)
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le (hw1.trans (le_max_left _ _))
    ((max_le (hw21.trans (le_max_left _ _)) (hw22.trans (le_max_right _ _))).trans
      (le_max_right _ _))

/-- Existence and uniqueness of the optimal control for `(eq:QP)` whenever $\mathcal{U}$ is
closed and convex, $\Gamma \succ 0$, and the feasible set is nonempty. -/
theorem existsUnique_isMinOn_cbfQp_of_nonempty
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h : EuclideanSpace ℝ (Fin n) → ℝ)
    (α : ℝ → ℝ) (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (hne : (cbfQpFeasibleSet U f g h α x).Nonempty) :
    ∃! u ∈ cbfQpFeasibleSet U f g h α x,
      IsMinOn (cbfQpObjective Γ k_d x) (cbfQpFeasibleSet U f g h α x) u :=
  existsUnique_isMinOn_of_coercive_strictConvexOn hne
    (isClosed_cbfQpFeasibleSet hU_closed f g h α x) (convex_cbfQpFeasibleSet hU_conv f g h α x)
    (continuous_cbfQpObjective Γ k_d x) (strictConvexOn_cbfQpObjective hΓ k_d x)
    (coercive_cbfQpObjective hΓ k_d x)

/-- Existence and uniqueness of the optimal control for `(eq:QP)` at every $x \in \mathcal{S}$
when $h$ is a control barrier function with witness $\alpha$. -/
theorem existsUnique_isMinOn_cbfQp
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h : EuclideanSpace ℝ (Fin n) → ℝ} {α : ℝ → ℝ}
    (hcbf : IsControlBarrierFunctionWith f g U h α)
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ superlevelSet h) :
    ∃! u ∈ cbfQpFeasibleSet U f g h α x,
      IsMinOn (cbfQpObjective Γ k_d x) (cbfQpFeasibleSet U f g h α x) u :=
  existsUnique_isMinOn_cbfQp_of_nonempty hU_closed hU_conv hΓ f g h α k_d x
    (nonempty_cbfQpFeasibleSet hcbf hx)

/-- Existence and uniqueness of the optimal control for `(eq:backupOP)` whenever $\mathcal{U}$ is
closed and convex, $\Gamma \succ 0$, and the feasible set is nonempty. -/
theorem existsUnique_isMinOn_backupOp_of_nonempty
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hne : (backupOpFeasibleSet U f g h h_b φ_b α α_b T x).Nonempty) :
    ∃! u ∈ backupOpFeasibleSet U f g h h_b φ_b α α_b T x,
      IsMinOn (cbfQpObjective Γ k_d x) (backupOpFeasibleSet U f g h h_b φ_b α α_b T x) u :=
  existsUnique_isMinOn_of_coercive_strictConvexOn hne
    (isClosed_backupOpFeasibleSet hU_closed f g h h_b φ_b α α_b T x)
    (convex_backupOpFeasibleSet hU_conv f g h h_b φ_b α α_b T x)
    (continuous_cbfQpObjective Γ k_d x) (strictConvexOn_cbfQpObjective hΓ k_d x)
    (coercive_cbfQpObjective hΓ k_d x)

/-- Existence and uniqueness of the optimal control for `(eq:backupOP)` across
$\mathcal{S}_{\rm I}(T)$ under `IsBackupData`, $C^1$ regularity of $f + g k_{\rm b}$,
$T \ge 0$, and compact $\mathcal{S}_{\rm I}(T)$. -/
theorem existsUnique_isMinOn_backupOp
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T))
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        ∃! u ∈ backupOpFeasibleSet U f g h h_b φ_b α α_b T x,
          IsMinOn (cbfQpObjective Γ k_d x) (backupOpFeasibleSet U f g h h_b φ_b α α_b T x) u := by
  obtain ⟨α, α_b, hα, hαb, hne⟩ := nonempty_backupOpFeasibleSet hback hfb_c1 hT hSI_comp
  exact ⟨α, α_b, hα, hαb, fun x hx ↦
    existsUnique_isMinOn_backupOp_of_nonempty hU_closed hU_conv hΓ
      f g h h_b φ_b α α_b T k_d x (hne x hx)⟩

/-- Existence and uniqueness of the optimal control for `(eq:backupOPdiscretized)` whenever
$\mathcal{U}$ is closed and convex, $\Gamma \succ 0$, and the feasible set is nonempty. -/
theorem existsUnique_isMinOn_backupOpDiscretized_of_nonempty
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (T : ℝ) (N_c : ℕ) (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n))
    (hne : (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x).Nonempty) :
    ∃! u ∈ backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x,
      IsMinOn (cbfQpObjective Γ k_d x)
        (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x) u :=
  existsUnique_isMinOn_of_coercive_strictConvexOn hne
    (isClosed_backupOpDiscretizedFeasibleSet hU_closed f g h h_b φ_b α α_b T N_c x)
    (convex_backupOpDiscretizedFeasibleSet hU_conv f g h h_b φ_b α α_b T N_c x)
    (continuous_cbfQpObjective Γ k_d x) (strictConvexOn_cbfQpObjective hΓ k_d x)
    (coercive_cbfQpObjective hΓ k_d x)

/-- Existence and uniqueness of the optimal control for `(eq:backupOPdiscretized)` across
$\mathcal{S}_{\rm I}(T)$ under `IsBackupData`, $C^1$ regularity of $f + g k_{\rm b}$,
$T \ge 0$, $N_{\rm c} > 0$, and compact $\mathcal{S}_{\rm I}(T)$. -/
theorem existsUnique_isMinOn_backupOpDiscretized
    {U : Set (EuclideanSpace ℝ (Fin m))} (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ}
    {h h_b : EuclideanSpace ℝ (Fin n) → ℝ}
    {k_b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hback : IsBackupData f g U h h_b k_b φ_b)
    (hfb_c1 : ContDiff ℝ 1 (closedLoopField f g k_b))
    {T : ℝ} (hT : 0 ≤ T) {N_c : ℕ} (hNc : 0 < N_c)
    (hSI_comp : IsCompact (backupEnlargedSet h h_b φ_b T))
    (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    ∃ α α_b : ℝ → ℝ, ODE.IsClassKInf α ∧ ODE.IsClassKInf α_b ∧
      ∀ x ∈ backupEnlargedSet h h_b φ_b T,
        ∃! u ∈ backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x,
          IsMinOn (cbfQpObjective Γ k_d x)
            (backupOpDiscretizedFeasibleSet U f g h h_b φ_b α α_b T N_c x) u := by
  obtain ⟨α, α_b, hα, hαb, hne⟩ :=
    nonempty_backupOpDiscretizedFeasibleSet hback hfb_c1 hT hNc hSI_comp
  exact ⟨α, α_b, hα, hαb, fun x hx ↦
    existsUnique_isMinOn_backupOpDiscretized_of_nonempty hU_closed hU_conv hΓ
      f g h h_b φ_b α α_b T N_c k_d x (hne x hx)⟩

/-- Unconditional existence and uniqueness of the optimal control-and-slack minimizer for the
slack-relaxed robust backup QP `(eq:backupOProbust)` at every state $x \in \mathbb{R}^n$ when
$\mathcal{U}$ is nonempty, closed, and convex, $\Gamma \succ 0$, $p_i > 0$, and $p_{\rm b} > 0$. -/
theorem existsUnique_isMinOn_robustBackupOp
    {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU_ne : U.Nonempty) (hU_closed : IsClosed U) (hU_conv : Convex ℝ U)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin m) ℝ) (h h_b : EuclideanSpace ℝ (Fin n) → ℝ)
    (φ_b : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (α α_b : ℝ → ℝ) (σ σ_b T : ℝ) (k_d : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    {N_c : ℕ} {p : Fin (N_c + 1) → ℝ} {p_b : ℝ}
    (hp : ∀ i : Fin (N_c + 1), 0 < p i) (hpb : 0 < p_b) (x : EuclideanSpace ℝ (Fin n)) :
    ∃! w ∈ robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x,
      IsMinOn (robustBackupOpObjective Γ k_d p p_b x)
        (robustBackupOpFeasibleSet U f g h h_b φ_b α α_b σ σ_b T N_c x) w :=
  existsUnique_isMinOn_of_coercive_strictConvexOn
    (nonempty_robustBackupOpFeasibleSet hU_ne f g h h_b φ_b α α_b σ σ_b T N_c x)
    (isClosed_robustBackupOpFeasibleSet hU_closed f g h h_b φ_b α α_b σ σ_b T N_c x)
    (convex_robustBackupOpFeasibleSet hU_conv f g h h_b φ_b α α_b σ σ_b T N_c x)
    (continuous_robustBackupOpObjective Γ k_d p p_b x)
    (strictConvexOn_robustBackupOpObjective hΓ k_d hp hpb x)
    (coercive_robustBackupOpObjective hΓ k_d hp hpb x)

end MinimizerExistenceUniqueness

section Table1Witness

/-- Positive-definite QP weight matrix $\Gamma = \mathrm{diag}\{1, 0.25\}$ from Table 1
(`2022_acc.tex:669`). -/
@[expose] noncomputable def unicycleQpWeightMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, 1 / 4]

theorem unicycleQpWeightMatrix_def :
    unicycleQpWeightMatrix = !![(1 : ℝ), 0; 0, 1 / 4] :=
  rfl

@[simp]
theorem unicycleQpWeightMatrix_apply (i j : Fin 2) :
    unicycleQpWeightMatrix i j = !![(1 : ℝ), 0; 0, 1 / 4] i j :=
  rfl

/-- Positive definiteness of the Table 1 weight matrix $\Gamma = \mathrm{diag}\{1, 0.25\}$. -/
theorem posDef_unicycleQpWeightMatrix : unicycleQpWeightMatrix.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [unicycleQpWeightMatrix]) fun x hx ↦ ?_
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra! h0
    exact hx (funext fun i ↦ by fin_cases i <;> [exact h0.1; exact h0.2])
  have hval : star x ⬝ᵥ unicycleQpWeightMatrix *ᵥ x = x 0 ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, unicycleQpWeightMatrix_apply]
    ring
  rw [hval]
  rcases hne with h0 | h1
  · linarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1)]
  · linarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1]

/-- Non-degenerate Table 1 witness (`2022_acc.tex:664–677`): with the non-identity positive-definite
weight matrix $\Gamma = \mathrm{diag}\{1, 0.25\}$, the nonempty bounded closed convex unicycle input
box $\mathcal{U} = [0.1, 0.2] \times [-0.3, 0.3]$, $N_{\rm c} = 80$, $T = 4$,
$\sigma = \sigma_{\rm b} = 0.1$, $\gamma = \gamma_{\rm b} = 1$, and $p_i = p_{\rm b} = 10^{18}$,
the robust backup QP `(eq:backupOProbust)` admits a unique minimizer at every state $x \in
\mathbb{R}^3$. -/
theorem existsUnique_robustBackupOp_tabParams_witness :
    unicycleQpWeightMatrix ≠ 1 ∧
    unicycleQpWeightMatrix.PosDef ∧
    (unicycleInputSet (1 / 10) (1 / 5) (3 / 10)).Nonempty ∧
    unicycleInputSet (1 / 10) (1 / 5) (3 / 10) ≠ Set.univ ∧
    Bornology.IsBounded (unicycleInputSet (1 / 10) (1 / 5) (3 / 10)) ∧
    IsClosed (unicycleInputSet (1 / 10) (1 / 5) (3 / 10)) ∧
    Convex ℝ (unicycleInputSet (1 / 10) (1 / 5) (3 / 10)) ∧
    ∀ (h h_b : EuclideanSpace ℝ (Fin 3) → ℝ)
      (φ_b : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (x : EuclideanSpace ℝ (Fin 3)),
      ∃! w ∈ robustBackupOpFeasibleSet (unicycleInputSet (1 / 10) (1 / 5) (3 / 10))
          unicycleDrift unicycleInputMatrix h h_b φ_b
          (fun r ↦ r) (fun r ↦ r) (1 / 10) (1 / 10) 4 80 x,
        IsMinOn
          (robustBackupOpObjective unicycleQpWeightMatrix
            (unicycleDesiredController (1 / 5) (1 / 2) 0 (1 / 2))
            (fun _ : Fin 81 ↦ (10 : ℝ) ^ 18) ((10 : ℝ) ^ 18) x)
          (robustBackupOpFeasibleSet (unicycleInputSet (1 / 10) (1 / 5) (3 / 10))
            unicycleDrift unicycleInputMatrix h h_b φ_b
            (fun r ↦ r) (fun r ↦ r) (1 / 10) (1 / 10) 4 80 x) w := by
  let U := unicycleInputSet (1 / 10) (1 / 5) (3 / 10)
  have hne_id : unicycleQpWeightMatrix ≠ 1 := fun heq ↦ by
    have h11 := congr_fun (congr_fun heq 1) 1
    simp only [unicycleQpWeightMatrix_apply, Matrix.one_apply_eq] at h11
    norm_num at h11
  have hU_ne : U.Nonempty := ⟨WithLp.toLp 2 ![1 / 10, 0], by
    simp [U, mem_unicycleInputSet_iff]; norm_num⟩
  have hU_ne_univ : U ≠ Set.univ := fun huniv ↦ by
    have hmem : WithLp.toLp 2 ![0, 0] ∈ U := huniv ▸ Set.mem_univ _
    simp only [U, mem_unicycleInputSet_iff, Matrix.cons_val_zero, mem_Icc] at hmem
    linarith [hmem.1.1]
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_iff_subset_closedBall 0).mpr
      ⟨1, fun u hu ↦ mem_closedBall_zero_iff.mpr ?_⟩
    rw [mem_unicycleInputSet_iff, mem_Icc, mem_Icc] at hu
    have hnorm_sq : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [norm_nonneg u, hu.1.1, hu.1.2, hu.2.1, hu.2.2]
  have hU_closed : IsClosed U := by
    rw [show U = ((EuclideanSpace.proj (0 : Fin 2)) ⁻¹' Icc (1 / 10 : ℝ) (1 / 5)) ∩
        ((EuclideanSpace.proj (1 : Fin 2)) ⁻¹' Icc (-(3 / 10 : ℝ)) (3 / 10)) by ext u; simp [U]]
    exact (isClosed_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous).inter
      (isClosed_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous)
  have hU_conv : Convex ℝ U := convex_unicycleInputSet (1 / 10) (1 / 5) (3 / 10)
  exact ⟨hne_id, posDef_unicycleQpWeightMatrix, hU_ne, hU_ne_univ, hU_bdd, hU_closed, hU_conv,
    fun h h_b φ_b x ↦ existsUnique_isMinOn_robustBackupOp hU_ne hU_closed hU_conv
      posDef_unicycleQpWeightMatrix unicycleDrift unicycleInputMatrix h h_b φ_b
      (fun r ↦ r) (fun r ↦ r) (1 / 10) (1 / 10) 4
      (unicycleDesiredController (1 / 5) (1 / 2) 0 (1 / 2))
      (fun _ ↦ by norm_num) (by norm_num) x⟩

end Table1Witness

end Papers.arxiv_2303_03247
