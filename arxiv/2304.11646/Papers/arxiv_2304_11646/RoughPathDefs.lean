module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Cellarosi, Zachary Selk, "Rough
   Paths above Weierstrass Functions", arXiv:2304.11646, https://arxiv.org/abs/2304.11646, DOI:
   https://doi.org/10.5802/crmath.635. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RoughPath.Sewing
public import PaperLib.Topology.ConstrainedRoughPaths.RoughPathSpace
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# Rough Path Spaces, Hölder Equivalence, and Young Integration on $[0, T]$

Formalization of Euclidean outer-product and transpose continuous linear maps, the equivalence
between single-parameter and two-parameter increment Hölder seminorms, Young's integration theorem
along arbitrary partitions, and step-two rough paths above Euclidean signals from Section 2
(lines 98–142) of `arXiv:2304.11646` (`main.tex`), modeled on
`EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ` over canonical rough-path and Hölder
spaces.

## Main declarations

- **Outer product and transpose CLMs**: `euclidOuterProdLinear`, `euclidOuterProdCLM`,
  `norm_euclidOuterProdCLM_apply_le`, `euclidTransposeCLM`, `norm_euclidTransposeCLM_apply_le`,
  `euclidTransposeCLM_euclidOuterProdCLM`.
- **Hölder equivalence and Young integration**:
  `holderWith_restrict_iff_twoParamHolderWith`, `memHolder_restrict_iff_memTwoParamHolder`,
  `nnHolderNorm_restrict_eq_nnTwoParamHolderNorm`, `tendsto_youngRiemannSum_bilinear`,
  `tendsto_youngRiemannSum_inner`, `tendsto_youngRiemannSum_euclidOuterProd`.
- **Rough-path seminorm and step-two rough paths above signals**:
  `roughPathNorm`, `norm_le_roughPathNorm`, `roughPathNorm_le_two_mul_norm`,
  `tendsto_iff_tendsto_roughPathNorm_sub`, `IsRoughPathAbove`,
  `mem_holderRoughPathSet_iff_isRoughPathAbove`,
  `exists_isRoughPathAbove_of_mem_holderRoughPathSet`.

## Source correspondence

- Def. 2.1 (`\label{def:Holder}`, lines 103–105):
  `nnHolderNorm_restrict_eq_nnTwoParamHolderNorm`.
- Thm. 2.2 (`\label{eq:Young-integral}`, lines 111–117):
  `tendsto_youngRiemannSum_bilinear`, `tendsto_youngRiemannSum_inner`,
  `tendsto_youngRiemannSum_euclidOuterProd`.
- Def. 2.3 (`\label{def:rough-path}`, lines 134–142): `roughPathNorm`, `IsRoughPathAbove`,
  `mem_holderRoughPathSet_iff_isRoughPathAbove`,
  `exists_isRoughPathAbove_of_mem_holderRoughPathSet`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped NNReal Matrix.Norms.Elementwise Topology

namespace Papers.arxiv_2304_11646

open RoughPath

/-! ### 1. Euclidean outer product and matrix transpose continuous linear maps -/

/-- Canonical $\mathbb{R}$-bilinear outer product $(u, v) \mapsto u \otimes v$ on $\mathbb{R}^d$,
sending $u, v$ to the $d \times d$ matrix with $(i, j)$-entry $u_i v_j$. -/
def euclidOuterProdLinear (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mk₂ ℝ (fun u v ↦ Matrix.of fun i j ↦ u.ofLp i * v.ofLp j)
    (fun _ _ _ ↦ by ext i j; simp [add_mul]) (fun _ _ _ ↦ by ext i j; simp [mul_assoc])
    (fun _ _ _ ↦ by ext i j; simp [mul_add]) (fun _ _ _ ↦ by ext i j; simp [mul_left_comm])

theorem euclidOuterProdLinear_def (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    euclidOuterProdLinear d u v = Matrix.of fun i j ↦ u.ofLp i * v.ofLp j := rfl

@[simp, grind =]
theorem euclidOuterProdLinear_apply (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclidOuterProdLinear d u v i j = u.ofLp i * v.ofLp j := rfl

/-- Elementwise norm bound $\|u \otimes v\| \le 1 \cdot \|u\| \, \|v\|$. -/
theorem norm_euclidOuterProdLinear_le (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖euclidOuterProdLinear d u v‖ ≤ (1 : ℝ) * ‖u‖ * ‖v‖ := by
  rw [one_mul]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mpr fun j ↦ ?_
  rw [euclidOuterProdLinear_apply, Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (PiLp.norm_apply_le u i) (PiLp.norm_apply_le v j) (abs_nonneg _) (norm_nonneg u)

/-- Continuous bilinear outer product $(u, v) \mapsto u \otimes v$ on $\mathbb{R}^d$. -/
noncomputable def euclidOuterProdCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous₂ (euclidOuterProdLinear d) 1 (norm_euclidOuterProdLinear_le d)

theorem euclidOuterProdCLM_def (d : ℕ) : euclidOuterProdCLM d =
    LinearMap.mkContinuous₂ (euclidOuterProdLinear d) 1 (norm_euclidOuterProdLinear_le d) := rfl

@[simp, grind =]
theorem euclidOuterProdCLM_apply (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    euclidOuterProdCLM d u v i j = u.ofLp i * v.ofLp j := rfl

/-- Submultiplicativity $\|u \otimes v\| \le \|u\| \, \|v\|$ for `euclidOuterProdCLM`. -/
theorem norm_euclidOuterProdCLM_apply_le (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    ‖euclidOuterProdCLM d u v‖ ≤ ‖u‖ * ‖v‖ := by
  change ‖euclidOuterProdLinear d u v‖ ≤ ‖u‖ * ‖v‖
  simpa only [one_mul] using norm_euclidOuterProdLinear_le d u v

/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ as a continuous $\mathbb{R}$-linear map. -/
noncomputable def euclidTransposeCLM (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mkContinuous (Matrix.transposeLinearEquiv (Fin d) (Fin d) ℝ ℝ).toLinearMap 1 fun M ↦ by
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i ↦
      (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun j ↦
        (norm_le_pi_norm (M j) i).trans (norm_le_pi_norm M j)

@[simp, grind =]
theorem euclidTransposeCLM_apply (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    euclidTransposeCLM d M = M.transpose := rfl

/-- Elementwise matrix norm bound $\|M^{\mathsf{T}}\| \le \|M\|$. -/
theorem norm_euclidTransposeCLM_apply_le (d : ℕ) (M : Matrix (Fin d) (Fin d) ℝ) :
    ‖euclidTransposeCLM d M‖ ≤ ‖M‖ := by
  rw [euclidTransposeCLM_apply]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun i ↦
    (pi_norm_le_iff_of_nonneg (norm_nonneg M)).mpr fun j ↦
      (norm_le_pi_norm (M j) i).trans (norm_le_pi_norm M j)

/-- Transpose compatibility $(u \otimes v)^{\mathsf{T}} = v \otimes u$ on $\mathbb{R}^d$. -/
theorem euclidTransposeCLM_euclidOuterProdCLM (d : ℕ) (u v : EuclideanSpace ℝ (Fin d)) :
    euclidTransposeCLM d (euclidOuterProdCLM d u v) = euclidOuterProdCLM d v u := by
  ext i j; simp [mul_comm]

/-! ### 2. Single-parameter vs two-parameter increment Hölder seminorm -/

section HolderEquivalence

variable {E : Type*}

/-- Equivalence between `HolderWith C α` of $f|_{[0, T]}$ and `TwoParamHolderWith C α` of its
chordal increment $(s, t) \mapsto f(t) - f(s)$ on $[0, T] \times [0, T]$. -/
theorem holderWith_restrict_iff_twoParamHolderWith [SeminormedAddCommGroup E] {C α : ℝ≥0}
    {T : ℝ} {f : ℝ → E} :
    HolderWith C α ((Set.Icc (0 : ℝ) T).domRestrict f) ↔
      TwoParamHolderWith C α
        (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1) := by
  rw [twoParamHolderWith_iff]
  refine ⟨fun hf s t ↦ by
    simpa only [Set.domRestrict_apply, dist_eq_norm, dist_comm t s] using hf.dist_le t s,
    fun h2 s t ↦ ?_⟩
  rw [edist_nndist, edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
    ← ENNReal.coe_mul, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  simpa only [Set.domRestrict_apply, coe_nndist, dist_eq_norm, NNReal.coe_mul,
    NNReal.coe_rpow, dist_comm t s] using h2 t s

/-- Equivalence between `MemHolder α` of $f|_{[0, T]}$ and `MemTwoParamHolder α` of its chordal
increment on $[0, T] \times [0, T]$. -/
theorem memHolder_restrict_iff_memTwoParamHolder [SeminormedAddCommGroup E] {α : ℝ≥0}
    {T : ℝ} {f : ℝ → E} :
    MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict f) ↔
      MemTwoParamHolder α
        (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1) := by
  rw [MemHolder, memTwoParamHolder_iff]
  exact exists_congr fun _ ↦ holderWith_restrict_iff_twoParamHolderWith

/-- For every $\alpha$-Hölder path $f$ on $[0, T]$, `nnHolderNorm` of $f|_{[0, T]}$ equals
`nnTwoParamHolderNorm` of its chordal increment. -/
theorem nnHolderNorm_restrict_eq_nnTwoParamHolderNorm [NormedAddCommGroup E] {α : ℝ≥0}
    {T : ℝ} {f : ℝ → E} (hf : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict f)) :
    nnHolderNorm α ((Set.Icc (0 : ℝ) T).domRestrict f) =
      nnTwoParamHolderNorm α
        (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ f st.2 - f st.1) := by
  have h2 := memHolder_restrict_iff_memTwoParamHolder.mp hf
  exact le_antisymm
    (holderWith_restrict_iff_twoParamHolderWith.mpr
      h2.twoParamHolderWith_nnTwoParamHolderNorm).nnholderNorm_le
    (holderWith_restrict_iff_twoParamHolderWith.mp hf.holderWith).nnTwoParamHolderNorm_le

end HolderEquivalence

/-! ### 3. Young's integral and partition-independent Riemann-Stieltjes convergence -/

section YoungRiemannSums

/-- Young's theorem for a continuous bilinear pairing $B : V \toL[\mathbb{R}] W \toL[\mathbb{R}] F$:
for $f \in C^\alpha([0, T], V)$ and $g \in C^\beta([0, T], W)$ with $\alpha + \beta > 1$, the
Riemann-Stieltjes sums converge along any sequence of ordered partitions of $[0, T]$ with mesh
tending to $0$ to `youngIntegral (fun s ↦ B (f s)) g (0, T)`. -/
theorem tendsto_youngRiemannSum_bilinear {V W F : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (B : V →L[ℝ] W →L[ℝ] F) {T : ℝ} (hT : 0 ≤ T) {α β : ℝ≥0} (hαβ : 1 < (α : ℝ) + (β : ℝ))
    {f : ℝ → V} {g : ℝ → W}
    (hf : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict f))
    (hg : MemHolder β ((Set.Icc (0 : ℝ) T).domRestrict g))
    {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 1) → ℝ}
    (hmono : ∀ n, Monotone (π n)) (h0 : ∀ n, π n 0 = 0)
    (hlast : ∀ n, π n (Fin.last (m n)) = T)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ k : Fin (m n),
      π n k.succ - π n k.castSucc ≤ δ) :
    Filter.Tendsto
      (fun n ↦ ∑ k : Fin (m n), B (f (π n k.castSucc)) (g (π n k.succ) - g (π n k.castSucc)))
      Filter.atTop (𝓝 (youngIntegral (fun s ↦ B (f s)) g (0, T))) := by
  obtain ⟨Cf, hCf⟩ := hf
  obtain ⟨Cg, hCg⟩ := hg
  have hCf_on : HolderOnWith Cf α f (Set.Icc (0 : ℝ) T) := HolderWith.restrict_iff.mp hCf
  have hCg_on : HolderOnWith Cg β g (Set.Icc (0 : ℝ) T) := HolderWith.restrict_iff.mp hCg
  have hBf : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T →
      ‖B (f t) - B (f s)‖ ≤ (‖B‖ * (Cf : ℝ)) * |t - s| ^ (α : ℝ) := fun s t hs ht ↦ by
    have hft := hCf_on.dist_le ht hs
    rw [dist_eq_norm, Real.dist_eq] at hft
    exact (map_sub B (f t) (f s) ▸ B.le_opNorm (f t - f s)).trans
      ((mul_le_mul_of_nonneg_left hft (norm_nonneg B)).trans_eq (by ring))
  have hg_le : ∀ ⦃s t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) T → t ∈ Set.Icc (0 : ℝ) T →
      ‖g t - g s‖ ≤ (Cg : ℝ) * |t - s| ^ (β : ℝ) := fun s t hs ht ↦ by
    have hgt := hCg_on.dist_le ht hs
    rwa [dist_eq_norm, Real.dist_eq] at hgt
  have hcob : ∀ ⦃s u t : ℝ⦄, s ∈ Set.Icc (0 : ℝ) T → u ∈ Set.Icc (0 : ℝ) T →
      t ∈ Set.Icc (0 : ℝ) T → s ≤ u → u ≤ t →
      ‖germCoboundary (youngGerm (fun r ↦ B (f r)) g) (s, u, t)‖ ≤
        ((‖B‖ * (Cf : ℝ)) * (Cg : ℝ)) * (timeControl (s, t) : ℝ) ^ ((β : ℝ) + (α : ℝ)) := by
    intro s u t hs hu ht hsu hut
    rw [timeControl_of_le (hsu.trans hut)]
    exact norm_germCoboundary_youngGerm_le β.coe_nonneg α.coe_nonneg Cg.coe_nonneg
      (mul_nonneg (norm_nonneg B) Cf.coe_nonneg) hg_le hBf hs hu ht hsu hut
  have htend := tendsto_partitionGermSum_sewingMap (isControlOn_timeControl (Set.Icc (0 : ℝ) T))
    continuous_timeControl.continuousOn (by linarith : 1 < (β : ℝ) + (α : ℝ)) (by positivity)
    hcob ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT hmono h0 hlast hmesh
  simpa only [youngIntegral_apply, partitionGermSum_def, youngGerm_apply] using htend

/-- Euclidean inner-product specialization of Young's theorem on $\mathbb{R}^d$. -/
theorem tendsto_youngRiemannSum_inner {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hαβ : 1 < (α : ℝ) + (β : ℝ)) {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict f))
    (hg : MemHolder β ((Set.Icc (0 : ℝ) T).domRestrict g))
    {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 1) → ℝ}
    (hmono : ∀ n, Monotone (π n)) (h0 : ∀ n, π n 0 = 0)
    (hlast : ∀ n, π n (Fin.last (m n)) = T)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ k : Fin (m n),
      π n k.succ - π n k.castSucc ≤ δ) :
    Filter.Tendsto
      (fun n ↦ ∑ k : Fin (m n), inner ℝ (f (π n k.castSucc)) (g (π n k.succ) - g (π n k.castSucc)))
      Filter.atTop (𝓝 (youngIntegral (fun s ↦ innerSL ℝ (f s)) g (0, T))) :=
  tendsto_youngRiemannSum_bilinear (innerSL ℝ) hT hαβ hf hg hmono h0 hlast hmesh

/-- Euclidean outer-product specialization of Young's theorem on $\mathbb{R}^d$. -/
theorem tendsto_youngRiemannSum_euclidOuterProd {d : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {α β : ℝ≥0} (hαβ : 1 < (α : ℝ) + (β : ℝ)) {f g : ℝ → EuclideanSpace ℝ (Fin d)}
    (hf : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict f))
    (hg : MemHolder β ((Set.Icc (0 : ℝ) T).domRestrict g))
    {m : ℕ → ℕ} {π : ∀ n : ℕ, Fin (m n + 1) → ℝ}
    (hmono : ∀ n, Monotone (π n)) (h0 : ∀ n, π n 0 = 0)
    (hlast : ∀ n, π n (Fin.last (m n)) = T)
    (hmesh : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in Filter.atTop, ∀ k : Fin (m n),
      π n k.succ - π n k.castSucc ≤ δ) :
    Filter.Tendsto
      (fun n ↦ ∑ k : Fin (m n),
        euclidOuterProdCLM d (f (π n k.castSucc)) (g (π n k.succ) - g (π n k.castSucc)))
      Filter.atTop (𝓝 (youngIntegral (fun s ↦ euclidOuterProdCLM d (f s)) g (0, T))) :=
  tendsto_youngRiemannSum_bilinear (euclidOuterProdCLM d) hT hαβ hf hg hmono h0 hlast hmesh

end YoungRiemannSums

/-! ### 4. Rough-path seminorm and step-two rough paths above signals -/

section RoughPathSeminorm

section Seminormed
variable {T : ℝ} {V W : Type*} [SeminormedAddCommGroup V] [SeminormedAddCommGroup W]

/-- The inhomogeneous rough-path sum seminorm
$\|(X, \mathbb{X})\|_{\alpha, 2\alpha} = \|X\|_\alpha + \|\mathbb{X}\|_{2\alpha}$ over $[0, T]$. -/
noncomputable def roughPathNorm (α : ℝ≥0) (X₁ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V)
    (X₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W) : ℝ :=
  (nnTwoParamHolderNorm α X₁ : ℝ) + (nnTwoParamHolderNorm (2 * α) X₂ : ℝ)

theorem roughPathNorm_def (α : ℝ≥0) (X₁ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V)
    (X₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W) :
    roughPathNorm α X₁ X₂ =
      (nnTwoParamHolderNorm α X₁ : ℝ) + (nnTwoParamHolderNorm (2 * α) X₂ : ℝ) := rfl

/-- Nonnegativity of `roughPathNorm`. -/
theorem roughPathNorm_nonneg (α : ℝ≥0) (X₁ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V)
    (X₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W) : 0 ≤ roughPathNorm α X₁ X₂ :=
  add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

@[simp, grind =]
theorem roughPathNorm_zero (α : ℝ≥0) :
    roughPathNorm α (0 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V)
      (0 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W) = 0 := by simp [roughPathNorm_def]

@[simp, grind =]
theorem roughPathNorm_neg (α : ℝ≥0) (X₁ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → V)
    (X₂ : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → W) :
    roughPathNorm α (-X₁) (-X₂) = roughPathNorm α X₁ X₂ := by simp [roughPathNorm_def]

end Seminormed

variable {T : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Lower norm comparison $\|(X, \mathbb{X})\| \le \|(X, \mathbb{X})\|_{\alpha, 2\alpha}$. -/
theorem norm_le_roughPathNorm {α : ℝ≥0} (Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) V ×
    TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) W) : ‖Z‖ ≤ roughPathNorm α Z.1 Z.2 := by
  rw [Prod.norm_def, roughPathNorm_def, TwoParamHolderSpace.norm_def Z.1,
    TwoParamHolderSpace.norm_def Z.2]
  exact max_le (le_add_of_nonneg_right (NNReal.coe_nonneg _))
    (le_add_of_nonneg_left (NNReal.coe_nonneg _))

/-- Upper norm comparison $\|(X, \mathbb{X})\|_{\alpha, 2\alpha} \le 2 \|(X, \mathbb{X})\|$. -/
theorem roughPathNorm_le_two_mul_norm {α : ℝ≥0} (Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) V ×
    TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) W) : roughPathNorm α Z.1 Z.2 ≤ 2 * ‖Z‖ := by
  rw [Prod.norm_def, roughPathNorm_def, TwoParamHolderSpace.norm_def Z.1,
    TwoParamHolderSpace.norm_def Z.2]
  linarith [le_max_left (nnTwoParamHolderNorm α Z.1 : ℝ) (nnTwoParamHolderNorm (2 * α) Z.2 : ℝ),
    le_max_right (nnTwoParamHolderNorm α Z.1 : ℝ) (nnTwoParamHolderNorm (2 * α) Z.2 : ℝ)]

/-- Convergence in `RoughPath.TwoParamHolderSpace` products is equivalent to convergence to $0$ of
`roughPathNorm` on differences. -/
theorem tendsto_iff_tendsto_roughPathNorm_sub {ι : Type*} {l : Filter ι} {α : ℝ≥0}
    {Zseq : ι → TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) V ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) W}
    {Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) V ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) W} :
    Filter.Tendsto Zseq l (𝓝 Z) ↔
      Filter.Tendsto (fun n ↦ roughPathNorm α ((Zseq n).1 - Z.1) ((Zseq n).2 - Z.2)) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h ↦ squeeze_zero (fun _ ↦ roughPathNorm_nonneg _ _ _)
    (fun n ↦ roughPathNorm_le_two_mul_norm (Zseq n - Z))
    (by simpa only [mul_zero] using h.const_mul (2 : ℝ)),
    fun h ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_le_roughPathNorm (Zseq n - Z)) h⟩

end RoughPathSeminorm

section RoughPathAbove

/-- Predicate stating that $(X, \mathbb{X})$ is an $\alpha$-Hölder rough path above
$X : \mathbb{R} \to \mathbb{R}^d$ on $[0, T]$. -/
def IsRoughPathAbove (d : ℕ) (α : ℝ≥0) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d))
    (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X) ∧
    (∀ s u t : Set.Icc (0 : ℝ) T,
      𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) = euclidOuterProdCLM d (X u - X s) (X t - X u)) ∧
    MemTwoParamHolder (2 * α) 𝕏

theorem isRoughPathAbove_def (d : ℕ) (α : ℝ≥0) (T : ℝ)
    (X : ℝ → EuclideanSpace ℝ (Fin d))
    (𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ) :
    IsRoughPathAbove d α T X 𝕏 =
      (MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X) ∧
        (∀ s u t : Set.Icc (0 : ℝ) T,
          𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) = euclidOuterProdCLM d (X u - X s) (X t - X u)) ∧
        MemTwoParamHolder (2 * α) 𝕏) := rfl

variable {d : ℕ} {α : ℝ≥0} {T : ℝ} {X : ℝ → EuclideanSpace ℝ (Fin d)}
  {𝕏 : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T → Matrix (Fin d) (Fin d) ℝ}

@[simp, grind =]
theorem isRoughPathAbove_iff :
    IsRoughPathAbove d α T X 𝕏 ↔
      MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X) ∧
        (∀ s u t : Set.Icc (0 : ℝ) T,
          𝕏 (s, t) - 𝕏 (s, u) - 𝕏 (u, t) = euclidOuterProdCLM d (X u - X s) (X t - X u)) ∧
        MemTwoParamHolder (2 * α) 𝕏 := Iff.rfl

/-- Bundles `IsRoughPathAbove d α T X 𝕏` into the ambient two-parameter Hölder Banach product. -/
noncomputable def IsRoughPathAbove.toRoughPathPair (h : IsRoughPathAbove d α T X 𝕏) :
    TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ) :=
  (TwoParamHolderSpace.ofMem
      (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ X st.2 - X st.1)
      (memHolder_restrict_iff_memTwoParamHolder.mp h.1),
    TwoParamHolderSpace.ofMem 𝕏 h.2.2)

theorem IsRoughPathAbove.toRoughPathPair_def (h : IsRoughPathAbove d α T X 𝕏) :
    h.toRoughPathPair = (TwoParamHolderSpace.ofMem
        (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ X st.2 - X st.1)
        (memHolder_restrict_iff_memTwoParamHolder.mp h.1),
      TwoParamHolderSpace.ofMem 𝕏 h.2.2) := rfl

@[simp, grind =]
theorem IsRoughPathAbove.fst_toRoughPathPair_apply (h : IsRoughPathAbove d α T X 𝕏)
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) : h.toRoughPathPair.1 st = X st.2 - X st.1 := rfl

@[simp, grind =]
theorem IsRoughPathAbove.snd_toRoughPathPair_apply (h : IsRoughPathAbove d α T X 𝕏)
    (st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T) : h.toRoughPathPair.2 st = 𝕏 st := rfl

/-- Every rough path above $X$ belongs to `RoughPath.holderRoughPathSet`. -/
theorem IsRoughPathAbove.toRoughPathPair_mem_holderRoughPathSet (h : IsRoughPathAbove d α T X 𝕏) :
    h.toRoughPathPair ∈ holderRoughPathSet (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T) := by
  refine mem_holderRoughPathSet_iff.mpr (isChenMultiplicative_iff.mpr fun s u t ↦ ?_)
  ext1
  · simp only [fst_chenMul, fst_toRoughPathPair_apply]; abel
  · simp only [snd_chenMul, snd_toRoughPathPair_apply, fst_toRoughPathPair_apply]
    change 𝕏 (s, t) = 𝕏 (s, u) + 𝕏 (u, t) + euclidOuterProdCLM d (X u - X s) (X t - X u)
    rw [← h.2.1 s u t]; abel

/-- Bundles `IsRoughPathAbove d α T X 𝕏` as an element of `RoughPath.HolderRoughPath`. -/
noncomputable def IsRoughPathAbove.toHolderRoughPath (h : IsRoughPathAbove d α T X 𝕏) :
    HolderRoughPath (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T) :=
  ⟨h.toRoughPathPair, h.toRoughPathPair_mem_holderRoughPathSet⟩

theorem IsRoughPathAbove.toHolderRoughPath_def (h : IsRoughPathAbove d α T X 𝕏) :
    h.toHolderRoughPath = ⟨h.toRoughPathPair, h.toRoughPathPair_mem_holderRoughPathSet⟩ := rfl

@[simp, grind =]
theorem IsRoughPathAbove.val_toHolderRoughPath (h : IsRoughPathAbove d α T X 𝕏) :
    h.toHolderRoughPath.1 = h.toRoughPathPair := rfl

/-- Exact bridge between `RoughPath.holderRoughPathSet` and `IsRoughPathAbove`. -/
theorem mem_holderRoughPathSet_iff_isRoughPathAbove
    (hX : MemHolder α ((Set.Icc (0 : ℝ) T).domRestrict X)) (h𝕏 : MemTwoParamHolder (2 * α) 𝕏) :
    (TwoParamHolderSpace.ofMem (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ X st.2 - X st.1)
        (memHolder_restrict_iff_memTwoParamHolder.mp hX),
      TwoParamHolderSpace.ofMem 𝕏 h𝕏) ∈
        holderRoughPathSet (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T) ↔
      IsRoughPathAbove d α T X 𝕏 := by
  refine ⟨fun hmem ↦ ⟨hX, fun s u t ↦ ?_, h𝕏⟩, fun h ↦ h.toRoughPathPair_mem_holderRoughPathSet⟩
  have hsnd : 𝕏 (s, t) = 𝕏 (s, u) + 𝕏 (u, t) + euclidOuterProdCLM d (X u - X s) (X t - X u) :=
    (mem_holderRoughPathSet_iff.mp hmem).snd_eq s u t
  rw [hsnd]; abel

/-- Converse reconstruction: for $T \ge 0$, every element of `RoughPath.holderRoughPathSet` arises
from a signal $X : \mathbb{R} \to \mathbb{R}^d$ satisfying `IsRoughPathAbove d α T X Z.2`. -/
theorem exists_isRoughPathAbove_of_mem_holderRoughPathSet (hT : 0 ≤ T)
    {Z : TwoParamHolderSpace α (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d)) ×
      TwoParamHolderSpace (2 * α) (Set.Icc (0 : ℝ) T) (Matrix (Fin d) (Fin d) ℝ)}
    (hZ : Z ∈ holderRoughPathSet (euclidOuterProdCLM d) α (Set.Icc (0 : ℝ) T)) :
    ∃ X : ℝ → EuclideanSpace ℝ (Fin d),
      (∀ s t : Set.Icc (0 : ℝ) T, Z.1 (s, t) = X t - X s) ∧
        IsRoughPathAbove d α T X Z.2 := by
  have hZ_chen := mem_holderRoughPathSet_iff.mp hZ
  let t₀ : Set.Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
  let clamp : ℝ → Set.Icc (0 : ℝ) T := fun r ↦
    ⟨max 0 (min r T), ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩⟩
  let X : ℝ → EuclideanSpace ℝ (Fin d) := fun r ↦ Z.1 (t₀, clamp r)
  have hclamp : ∀ s : Set.Icc (0 : ℝ) T, clamp s = s := fun s ↦ by
    ext; simp [clamp, min_eq_left s.2.2, max_eq_right s.2.1]
  have hinc : ∀ s t : Set.Icc (0 : ℝ) T, Z.1 (s, t) = X t - X s := fun s t ↦ by
    have hadd : Z.1 (t₀, t) = Z.1 (t₀, s) + Z.1 (s, t) := hZ_chen.fst_add t₀ s t
    dsimp only [X]; rw [hclamp s, hclamp t, hadd]; abel
  refine ⟨X, hinc, ?_, fun s u t ↦ ?_, Z.2.memTwoParamHolder⟩
  · rw [memHolder_restrict_iff_memTwoParamHolder]
    have heq : (fun st : Set.Icc (0 : ℝ) T × Set.Icc (0 : ℝ) T ↦ X st.2 - X st.1) = Z.1 :=
      funext fun ⟨s, t⟩ ↦ (hinc s t).symm
    rw [heq]; exact Z.1.memTwoParamHolder
  · have hsnd : Z.2 (s, t) =
        Z.2 (s, u) + Z.2 (u, t) + euclidOuterProdCLM d (Z.1 (s, u)) (Z.1 (u, t)) :=
      hZ_chen.snd_eq s u t
    rw [hinc s u, hinc u t] at hsnd; rw [hsnd]; abel

end RoughPathAbove

end Papers.arxiv_2304_11646
