module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Shirandami, "Dense forests
   constructed from grids", arXiv:2303.14719 (arXiv:2303.14719v2),
   https://arxiv.org/abs/2303.14719, DOI: https://doi.org/10.1007/s00209-023-03331-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Geometry.Sphere.BiSphericalCap
public import PaperLib.NumberTheory.DiophantineApproximation.InhomogeneousTransference

/-!
# Filling Times for Linear Flows on the Torus

Complete, `sorry`-free Lean 4 formalization under standard Lean axioms of quantitative
filling-time bounds for linear flows on the flat torus $\mathbb{R}^n / \mathbb{Z}^n$ with respect
to the supremum norm (`arXiv:2303.14719v2`, Section 3): continuous flows $\Delta_T(u)$, discrete
return maps $\Sigma_T(u)$, Cassels' inhomogeneous transference principle, and the projective
Diophantine obstruction to $\delta$-density.

## Main declarations

- `torusSupNorm`, `torusSupNorm_def`, `torusSupNorm_nonneg`, `torusSupNorm_le_half`,
  `distToInt_le_torusSupNorm`, `torusSupNorm_le_iff`, `torusSupNorm_lt_iff`, `torusSupNorm_zero`,
  `torusSupNorm_neg`, `torusSupNorm_add_intCast`, `torusSupNorm_sub_intCast`,
  `torusSupNorm_sub_comm`, `torusSupNorm_comp_equiv`, `torusSupNorm_le_norm_sub_intCast`,
  `exists_int_norm_sub_eq_torusSupNorm`, `torusSupNorm_eq_sInf_norm_sub_intCast`: supremum-norm
  distance to $\mathbb{Z}^n$.
- `IsTorusDeltaDense`, `isTorusDeltaDense_iff`, `isTorusDeltaDense_iff_Ico`,
  `IsTorusDeltaDense.mono_set`, `IsTorusDeltaDense.mono_radius`,
  `isTorusDeltaDense_image_comp_equiv`: torus $\delta$-density.
- `linearFlowSet`, `linearFlowSet_def`, `mem_linearFlowSet_iff`, `linearFlowSet_mono`,
  `isTorusDeltaDense_linearFlowSet_iff_fract`, `discreteFlowSet`, `discreteFlowSet_def`,
  `mem_discreteFlowSet_iff`, `discreteFlowSet_mono`: flows $\Delta_T(u)$ and $\Sigma_T(u)$.
- `inv_sqrt_le_abs_last_of_mem_sphere`: sphere coordinate-maximum lower bound.
- `lft2_literal_counterexample`: refutation of the literal $\Delta_{\sqrt{d+1}\,S}(u)$ transfer
  bound at $d = 1$, $S = 1$, $\delta = 19 / 100$.
- `isTorusDeltaDense_linearFlowSet_of_discreteFlowSet_div`,
  `isTorusDeltaDense_linearFlowSet_of_discreteFlowSet`: sharp repaired
  $\Delta_{\sqrt{d+1}\,(S + 1 / 2)}(u)$ transfer bound.
- `cassels_transference_paper`: matrix supremum-norm Cassels transference.
- `isTorusDeltaDense_linearFlowSet_of_diophantine`: Diophantine lower bound implying
  $\delta$-density of $\Delta_{\sqrt{d+1}\,S}(u)$ (unmodified bound).
- `exists_int_vec_of_not_isTorusDeltaDense_linearFlowSet`: projective Diophantine obstruction when
  $\Delta_{\sqrt{d+1}\,S}(u)$ is not $\delta$-dense (unmodified bound).
- `exists_torusDeltaDense_witnesses`: non-vacuity and sharpness witnesses.

## Source correspondence

Read against `main.tex` (`arXiv:2303.14719v2`, Notation and
Section 3):
- Notation (`\|x\| = \min \{\|x - q\|_\infty : q \in \mathbb{Z}^n\}`): `torusSupNorm`,
  `torusSupNorm_eq_sInf_norm_sub_intCast`.
- Equation `\label{flow set}`: `linearFlowSet`, `discreteFlowSet`, `IsTorusDeltaDense`.
- Lemma `\label{LFT2}`: refuted literally by `lft2_literal_counterexample`, repaired sharply by
  `isTorusDeltaDense_linearFlowSet_of_discreteFlowSet`.
- Proposition `\label{transference theorem}`: `cassels_transference_paper`.
- Lemma `\label{LFT3}`: `isTorusDeltaDense_linearFlowSet_of_diophantine`.
- Proposition `\label{LFT4}`: `exists_int_vec_of_not_isTorusDeltaDense_linearFlowSet`.

## Formalization Notes

- **Erratum 2**: $\delta$-density of $\Sigma_S(u)$ in $[0, 1)^d$ does not imply
  $\delta$-density of $\Delta_{\sqrt{d+1}\,S}(u)$ in $[0, 1)^{d+1}$ because
  $\Delta_{|u_{d+1}|^{-1} S}(u)$ meets $F_0$ at $2 S + 1$ points (both endpoints $\pm S$) but meets
  every interior slice $F_\sigma$ ($\sigma \in (0, 1)$) only $2 S$ times. At $d = 1$, $S = 1$,
  $\delta = 19 / 100$, $u = (2 / \sqrt{13}, 3 / \sqrt{13})$, $\Sigma_1(u)$ is $19 / 100$-dense
  while $\Delta_{\sqrt{2}}(u)$ stays at torus distance $\ge 1 / 5$ from $(0, 1 / 2)$
  (`lft2_literal_counterexample`). Extending to $\Delta_{\sqrt{d+1}\,(S + 1 / 2)}(u)$ repairs
  `\label{LFT2}` sharply (`isTorusDeltaDense_linearFlowSet_of_discreteFlowSet`), while
  `\label{LFT3}` and `\label{LFT4}` hold unmodified via strict Cassels transference
  ($|m| < S \Rightarrow |m| \le S - 1$ and $(S - 1) + 1 / 2 \le S$).
-/

public section

namespace Papers.arxiv_2303_14719

/-! ### Torus Supremum Norm and $\delta$-Density -/

section TorusNorm

variable {n : ℕ}

/-- Distance from `x : Fin n → ℝ` to the integer lattice `ℤ ^ n` in the supremum norm, equal to
`max_i Real.distToInt (x i)` (and `0` when `n = 0`). -/
noncomputable def torusSupNorm (x : Fin n → ℝ) : ℝ :=
  ((Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (Real.distToInt (x i)) : NNReal) : ℝ)

/-- Definitional unfolding of `torusSupNorm`. -/
theorem torusSupNorm_def (x : Fin n → ℝ) :
    torusSupNorm x =
      ((Finset.univ.sup fun i : Fin n ↦ Real.toNNReal (Real.distToInt (x i)) : NNReal) : ℝ) := by
  rfl

/-- `torusSupNorm` is nonnegative. -/
theorem torusSupNorm_nonneg (x : Fin n → ℝ) : 0 ≤ torusSupNorm x := by
  rw [torusSupNorm_def]; exact NNReal.coe_nonneg _

/-- Each coordinate's nearest-integer distance is bounded above by `torusSupNorm`. -/
theorem distToInt_le_torusSupNorm (x : Fin n → ℝ) (i : Fin n) :
    Real.distToInt (x i) ≤ torusSupNorm x := by
  rw [torusSupNorm_def, ← Real.coe_toNNReal (Real.distToInt (x i)) (Real.distToInt_nonneg _)]
  exact_mod_cast Finset.le_sup (f := fun j : Fin n ↦ Real.toNNReal (Real.distToInt (x j)))
    (Finset.mem_univ i)

/-- For `0 ≤ δ`, `torusSupNorm x ≤ δ` iff every coordinate satisfies `Real.distToInt (x i) ≤ δ`. -/
theorem torusSupNorm_le_iff {x : Fin n → ℝ} {δ : ℝ} (hδ : 0 ≤ δ) :
    torusSupNorm x ≤ δ ↔ ∀ i : Fin n, Real.distToInt (x i) ≤ δ := by
  rw [torusSupNorm_def]; conv_lhs => rw [← Real.coe_toNNReal δ hδ]
  rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  simp only [Finset.mem_univ, true_implies, Real.toNNReal_le_toNNReal_iff hδ]

/-- For `0 < δ`, `torusSupNorm x < δ` iff every coordinate satisfies `Real.distToInt (x i) < δ`. -/
theorem torusSupNorm_lt_iff {x : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) :
    torusSupNorm x < δ ↔ ∀ i : Fin n, Real.distToInt (x i) < δ := by
  rw [torusSupNorm_def]; conv_lhs => rw [← Real.coe_toNNReal δ hδ.le]
  rw [NNReal.coe_lt_coe, Finset.sup_lt_iff (by simpa using Real.toNNReal_pos.mpr hδ)]
  simp only [Finset.mem_univ, true_implies, Real.toNNReal_lt_toNNReal_iff hδ]

/-- `torusSupNorm` is at most `1 / 2`. -/
theorem torusSupNorm_le_half (x : Fin n → ℝ) : torusSupNorm x ≤ 1 / 2 :=
  (torusSupNorm_le_iff (by norm_num)).mpr fun i ↦ Real.distToInt_le_half (x i)

@[simp, grind =]
theorem torusSupNorm_zero : torusSupNorm (0 : Fin n → ℝ) = 0 :=
  le_antisymm ((torusSupNorm_le_iff le_rfl).mpr fun _ ↦ by simp) (torusSupNorm_nonneg _)

@[simp, grind =]
theorem torusSupNorm_neg (x : Fin n → ℝ) : torusSupNorm (-x) = torusSupNorm x := by
  rw [torusSupNorm_def, torusSupNorm_def]; simp

@[simp]
theorem torusSupNorm_add_intCast (x : Fin n → ℝ) (q : Fin n → ℤ) :
    torusSupNorm (x + fun i ↦ (q i : ℝ)) = torusSupNorm x := by
  rw [torusSupNorm_def, torusSupNorm_def]; simp

@[simp]
theorem torusSupNorm_sub_intCast (x : Fin n → ℝ) (q : Fin n → ℤ) :
    torusSupNorm (x - fun i ↦ (q i : ℝ)) = torusSupNorm x := by
  rw [torusSupNorm_def, torusSupNorm_def]; simp

/-- `torusSupNorm (x - y)` is symmetric in `x` and `y`. -/
theorem torusSupNorm_sub_comm (x y : Fin n → ℝ) : torusSupNorm (x - y) = torusSupNorm (y - x) := by
  rw [← torusSupNorm_neg (x - y), neg_sub]

/-- Permuting coordinates preserves `torusSupNorm`. -/
theorem torusSupNorm_comp_equiv (e : Fin n ≃ Fin n) (x : Fin n → ℝ) :
    torusSupNorm (x ∘ e) = torusSupNorm x :=
  le_antisymm
    ((torusSupNorm_le_iff (torusSupNorm_nonneg x)).mpr fun i ↦ distToInt_le_torusSupNorm x (e i))
    ((torusSupNorm_le_iff (torusSupNorm_nonneg _)).mpr fun i ↦ by
      simpa [Function.comp_apply] using distToInt_le_torusSupNorm (x ∘ e) (e.symm i))

/-- `torusSupNorm x` is bounded above by the supremum norm `‖x - q‖` for every `q : Fin n → ℤ`. -/
theorem torusSupNorm_le_norm_sub_intCast (x : Fin n → ℝ) (q : Fin n → ℤ) :
    torusSupNorm x ≤ ‖x - fun i ↦ (q i : ℝ)‖ :=
  (torusSupNorm_le_iff (norm_nonneg _)).mpr fun i ↦
    (Real.distToInt_le_abs_sub_int (x i) (q i)).trans <| by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - fun j ↦ (q j : ℝ)) i

/-- Some integer vector `q : Fin n → ℤ` attains `‖x - q‖ = torusSupNorm x`. -/
theorem exists_int_norm_sub_eq_torusSupNorm (x : Fin n → ℝ) :
    ∃ q : Fin n → ℤ, ‖x - fun i ↦ (q i : ℝ)‖ = torusSupNorm x := by
  choose q hq using fun i : Fin n ↦ Real.exists_int_abs_sub_eq_distToInt (x i)
  refine ⟨q, le_antisymm ((pi_norm_le_iff_of_nonneg (torusSupNorm_nonneg x)).mpr fun i ↦ ?_)
    (torusSupNorm_le_norm_sub_intCast x q)⟩
  simpa [Pi.sub_apply, Real.norm_eq_abs, hq i] using distToInt_le_torusSupNorm x i

/-- Infimum characterization `torusSupNorm x = inf {‖x - q‖_∞ : q ∈ ℤ^n}`. -/
theorem torusSupNorm_eq_sInf_norm_sub_intCast (x : Fin n → ℝ) :
    torusSupNorm x = sInf (Set.range fun q : Fin n → ℤ ↦ ‖x - fun i ↦ (q i : ℝ)‖) := by
  refine le_antisymm (le_csInf ⟨‖x - fun _ ↦ ((0 : ℤ) : ℝ)‖, 0, rfl⟩ ?_) ?_
  · rintro _ ⟨q, rfl⟩; exact torusSupNorm_le_norm_sub_intCast x q
  · obtain ⟨q, hq⟩ := exists_int_norm_sub_eq_torusSupNorm x
    exact csInf_le ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩ ⟨q, hq⟩

end TorusNorm

section DensityAndFlows

variable {n : ℕ}

/-- A subset `S ⊆ ℝ^n` is `δ`-dense in the `n`-torus `ℝ^n / ℤ^n` with respect to the supremum
norm if every `x : Fin n → ℝ` lies within strict `torusSupNorm`-distance `< δ` of some `y ∈ S`. -/
def IsTorusDeltaDense (S : Set (Fin n → ℝ)) (δ : ℝ) : Prop :=
  ∀ x : Fin n → ℝ, ∃ y ∈ S, torusSupNorm (y - x) < δ

@[simp, grind =]
theorem isTorusDeltaDense_iff {S : Set (Fin n → ℝ)} {δ : ℝ} :
    IsTorusDeltaDense S δ ↔ ∀ x : Fin n → ℝ, ∃ y ∈ S, torusSupNorm (y - x) < δ := by rfl

/-- `IsTorusDeltaDense` is equivalent to testing targets `x` in the fundamental cube `[0, 1)^n`. -/
theorem isTorusDeltaDense_iff_Ico {S : Set (Fin n → ℝ)} {δ : ℝ} :
    IsTorusDeltaDense S δ ↔
      ∀ x : Fin n → ℝ, (∀ i, x i ∈ Set.Ico (0 : ℝ) 1) →
        ∃ y ∈ S, torusSupNorm (y - x) < δ := by
  refine ⟨fun h x _ ↦ h x, fun h x ↦ ?_⟩
  obtain ⟨y, hyS, hyd⟩ := h (fun i ↦ Int.fract (x i)) fun i ↦
    ⟨Int.fract_nonneg (x i), Int.fract_lt_one (x i)⟩
  have heq : y - x = (y - fun i ↦ Int.fract (x i)) - fun i ↦ ((⌊x i⌋ : ℤ) : ℝ) := by
    ext i; simp only [Pi.sub_apply, Int.fract]; ring
  exact ⟨y, hyS, by rwa [heq, torusSupNorm_sub_intCast]⟩

/-- Enlarging the set preserves `IsTorusDeltaDense`. -/
theorem IsTorusDeltaDense.mono_set {S T : Set (Fin n → ℝ)} {δ : ℝ}
    (hS : IsTorusDeltaDense S δ) (hST : S ⊆ T) : IsTorusDeltaDense T δ := fun x ↦
  let ⟨y, hyS, hyd⟩ := hS x; ⟨y, hST hyS, hyd⟩

/-- Increasing the radius preserves `IsTorusDeltaDense`. -/
theorem IsTorusDeltaDense.mono_radius {S : Set (Fin n → ℝ)} {δ₁ δ₂ : ℝ}
    (hS : IsTorusDeltaDense S δ₁) (hδ : δ₁ ≤ δ₂) : IsTorusDeltaDense S δ₂ := fun x ↦
  let ⟨y, hyS, hyd⟩ := hS x; ⟨y, hyS, hyd.trans_le hδ⟩

/-- Permuting coordinates preserves `IsTorusDeltaDense`. -/
theorem isTorusDeltaDense_image_comp_equiv (e : Fin n ≃ Fin n) (S : Set (Fin n → ℝ)) (δ : ℝ) :
    IsTorusDeltaDense ((fun y : Fin n → ℝ ↦ y ∘ e) '' S) δ ↔ IsTorusDeltaDense S δ := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨_, ⟨y, hyS, rfl⟩, hyd⟩ := h (x ∘ e)
    refine ⟨y, hyS, ?_⟩
    rwa [show y ∘ e - x ∘ e = (y - x) ∘ e from rfl, torusSupNorm_comp_equiv] at hyd
  · obtain ⟨y, hyS, hyd⟩ := h (x ∘ e.symm)
    have hcomp : y ∘ e - x = (y - x ∘ e.symm) ∘ e := by ext i; simp [Function.comp_apply]
    exact ⟨y ∘ e, ⟨y, hyS, rfl⟩, by rwa [hcomp, torusSupNorm_comp_equiv]⟩

/-- The continuous linear flow trajectory `Δ_T(u) = {t • u : t ∈ [-T, T]}` in `ℝ^n`, viewed
modulo `ℤ^n` via `torusSupNorm`. -/
def linearFlowSet (u : EuclideanSpace ℝ (Fin n)) (T : ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ t ∈ Set.Icc (-T) T, y = fun i ↦ t * u i}

/-- Definitional unfolding of `linearFlowSet`. -/
theorem linearFlowSet_def (u : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    linearFlowSet u T = {y | ∃ t ∈ Set.Icc (-T) T, y = fun i ↦ t * u i} := by rfl

@[simp, grind =]
theorem mem_linearFlowSet_iff {u : EuclideanSpace ℝ (Fin n)} {T : ℝ} {y : Fin n → ℝ} :
    y ∈ linearFlowSet u T ↔ ∃ t ∈ Set.Icc (-T) T, y = fun i ↦ t * u i := by rfl

/-- `linearFlowSet u T` is monotone in `T`. -/
theorem linearFlowSet_mono (u : EuclideanSpace ℝ (Fin n)) {T₁ T₂ : ℝ} (hT : T₁ ≤ T₂) :
    linearFlowSet u T₁ ⊆ linearFlowSet u T₂ := by
  rintro y ⟨t, ht, rfl⟩; exact ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

/-- Reducing `linearFlowSet` modulo `1` via `Int.fract` does not affect `IsTorusDeltaDense`. -/
theorem isTorusDeltaDense_linearFlowSet_iff_fract (u : EuclideanSpace ℝ (Fin n)) (T δ : ℝ) :
    IsTorusDeltaDense ((fun y : Fin n → ℝ ↦ fun i ↦ Int.fract (y i)) '' linearFlowSet u T) δ ↔
      IsTorusDeltaDense (linearFlowSet u T) δ := by
  have hfract : ∀ y x : Fin n → ℝ,
      torusSupNorm ((fun i ↦ Int.fract (y i)) - x) = torusSupNorm (y - x) := fun y x ↦ by
    have heq : (fun i ↦ Int.fract (y i)) - x = (y - x) - fun i ↦ ((⌊y i⌋ : ℤ) : ℝ) := by
      ext i; simp only [Pi.sub_apply, Int.fract]; ring
    rw [heq, torusSupNorm_sub_intCast]
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨_, ⟨y, hy, rfl⟩, hyd⟩ := h x; exact ⟨y, hy, by rwa [hfract] at hyd⟩
  · obtain ⟨y, hy, hyd⟩ := h x; exact ⟨fun i ↦ Int.fract (y i), ⟨y, hy, rfl⟩, by rwa [hfract]⟩

/-- The discrete return-map trajectory
`Σ_T(u) = {m * (u_1 / u_{d+1}, ..., u_d / u_{d+1}) : m ∈ [-T, T] ∩ ℤ}` in `ℝ^d`, viewed modulo
`ℤ^d` via `torusSupNorm`. -/
def discreteFlowSet {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (T : ℝ) : Set (Fin d → ℝ) :=
  {y | ∃ m : ℤ, (-T ≤ (m : ℝ) ∧ (m : ℝ) ≤ T) ∧
    y = fun i : Fin d ↦ (m : ℝ) * (u i.castSucc / u (Fin.last d))}

/-- Definitional unfolding of `discreteFlowSet`. -/
theorem discreteFlowSet_def {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) (T : ℝ) :
    discreteFlowSet u T =
      {y | ∃ m : ℤ, (-T ≤ (m : ℝ) ∧ (m : ℝ) ≤ T) ∧
        y = fun i : Fin d ↦ (m : ℝ) * (u i.castSucc / u (Fin.last d))} := by rfl

@[simp, grind =]
theorem mem_discreteFlowSet_iff {d : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1))} {T : ℝ}
    {y : Fin d → ℝ} :
    y ∈ discreteFlowSet u T ↔
      ∃ m : ℤ, (-T ≤ (m : ℝ) ∧ (m : ℝ) ≤ T) ∧
        y = fun i : Fin d ↦ (m : ℝ) * (u i.castSucc / u (Fin.last d)) := by rfl

/-- `discreteFlowSet u T` is monotone in `T`. -/
theorem discreteFlowSet_mono {d : ℕ} (u : EuclideanSpace ℝ (Fin (d + 1))) {T₁ T₂ : ℝ}
    (hT : T₁ ≤ T₂) : discreteFlowSet u T₁ ⊆ discreteFlowSet u T₂ := by
  rintro y ⟨m, hm, rfl⟩; exact ⟨m, ⟨by linarith [hm.1], by linarith [hm.2]⟩, rfl⟩

end DensityAndFlows

/-! ### Coordinate-Maximum Lower Bound on the Unit Sphere -/

/-- If `u` lies on the unit sphere in `ℝ^{d+1}` and its last coordinate maximizes `|u i|`, then
`1 / √(d + 1) ≤ |u (Fin.last d)|`. -/
theorem inv_sqrt_le_abs_last_of_mem_sphere {d : ℕ}
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hmax : ∀ i : Fin (d + 1), |(u : EuclideanSpace ℝ (Fin (d + 1))) i| ≤
      |(u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)|) :
    1 / Real.sqrt ((d : ℝ) + 1) ≤ |(u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)| := by
  have hsum : (1 : ℝ) ≤ ((d : ℝ) + 1) * |u.1 (Fin.last d)| ^ 2 := calc
    (1 : ℝ) = ‖u.1‖ ^ 2 := by rw [norm_eq_of_mem_sphere u, one_pow]
    _ = ∑ i : Fin (d + 1), |u.1 i| ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]; exact Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
    _ ≤ ∑ _i : Fin (d + 1), |u.1 (Fin.last d)| ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hmax i) 2
    _ = ((d : ℝ) + 1) * |u.1 (Fin.last d)| ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  rw [← sq_le_sq₀ (by positivity) (abs_nonneg _), div_pow, one_pow, Real.sq_sqrt hd1.le,
    div_le_iff₀ hd1]; linarith

/-! ### Discrete-to-Continuous Transfer: Erratum Counterexample and Sharp Repair -/

/-- Concrete counterexample showing that `δ`-density of `Σ_S(u)` does not imply `δ`-density of
`Δ_{√(d + 1) * S}(u)`: for `d = 1`, `S = 1`, `δ = 19 / 100`, and `u = (2 / √13, 3 / √13) ∈ S^1`,
we have `‖u‖_∞ = |u 1|` and `discreteFlowSet u 1` is `19 / 100`-dense, yet every point of
`linearFlowSet u (√2 * 1)` lies at `torusSupNorm`-distance at least `1 / 5 > 19 / 100` from
`(0, 1 / 2)`, refuting both strict and non-strict `19 / 100`-density. -/
theorem lft2_literal_counterexample :
    ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (∀ i : Fin 2, |(u : EuclideanSpace ℝ (Fin 2)) i| ≤
        |(u : EuclideanSpace ℝ (Fin 2)) (Fin.last 1)|) ∧
      IsTorusDeltaDense (discreteFlowSet (u : EuclideanSpace ℝ (Fin 2)) (1 : ℕ)) (19 / 100) ∧
      ¬ IsTorusDeltaDense
          (linearFlowSet (u : EuclideanSpace ℝ (Fin 2)) (Real.sqrt ((1 : ℝ) + 1) * (1 : ℕ)))
          (19 / 100) ∧
      ∃ x : Fin 2 → ℝ, ∀ y ∈ linearFlowSet (u : EuclideanSpace ℝ (Fin 2))
          (Real.sqrt ((1 : ℝ) + 1) * (1 : ℕ)),
        (1 / 5 : ℝ) ≤ torusSupNorm (y - x) := by
  have hs13 : (0 : ℝ) < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 / Real.sqrt 13, 3 / Real.sqrt 13]
  have hv_norm : ‖v‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg v) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)]
    norm_num
  have hratio : v 0 / v 1 = 2 / 3 := by
    simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hs13.ne']
  have hfar : ∀ y ∈ linearFlowSet v (Real.sqrt ((1 : ℝ) + 1) * (1 : ℕ)),
      (1 / 5 : ℝ) ≤ torusSupNorm (y - ![0, 1 / 2]) := by
    intro y hy; by_contra hlt; push Not at hlt; obtain ⟨t, ht, rfl⟩ := hy
    have hs_abs : |t * (3 / Real.sqrt 13)| < 6 / 5 := by
      have ht_abs : |t| ≤ Real.sqrt 2 := by rw [abs_le]; norm_num at ht; exact ht
      have hsq : (|t| * (3 / Real.sqrt 13)) ^ 2 < (6 / 5 : ℝ) ^ 2 := calc
        (|t| * (3 / Real.sqrt 13)) ^ 2 ≤ (Real.sqrt 2 * (3 / Real.sqrt 13)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right ht_abs (by positivity)) 2
        _ = 18 / 13 := by
            rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]; norm_num
        _ < (6 / 5 : ℝ) ^ 2 := by norm_num
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 3 / Real.sqrt 13 by positivity)]
      exact (sq_lt_sq₀ (by positivity) (by norm_num)).mp hsq
    set s : ℝ := t * (3 / Real.sqrt 13)
    have h0 : Real.distToInt ((2 / 3) * s) < 1 / 5 := by
      have h := ((torusSupNorm_lt_iff (by norm_num)).mp hlt) 0
      rwa [Pi.sub_apply, show t * v 0 - (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) 0 = (2 / 3) * s by
        simp only [v, s, Matrix.cons_val_zero]; field_simp [hs13.ne']; ring] at h
    have h1 : Real.distToInt (s - 1 / 2) < 1 / 5 := by
      have h := ((torusSupNorm_lt_iff (by norm_num)).mp hlt) 1
      rwa [Pi.sub_apply, show t * v 1 - (![(0 : ℝ), 1 / 2] : Fin 2 → ℝ) 1 = s - 1 / 2 by
        simp only [v, s, Matrix.cons_val_one, Matrix.cons_val_fin_one]] at h
    obtain ⟨k, hk⟩ := Real.exists_int_abs_sub_eq_distToInt (s - 1 / 2)
    rw [← hk, abs_lt] at h1; have hs_bounds := abs_lt.mp hs_abs
    have hk_le : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    have hk_ge : -2 < k := by exact_mod_cast (by linarith : (-2 : ℝ) < k)
    rcases (by omega : k = 0 ∨ k = -1) with rfl | rfl
    · linarith [Real.distToInt_eq_of_mem_Icc_zero_half (x := (2 / 3) * s)
        ⟨by linarith, by linarith⟩]
    · have hval : Real.distToInt ((2 / 3) * s) = -(2 / 3) * s := by
        rw [← Real.distToInt_neg]
        simpa [neg_mul] using Real.distToInt_eq_of_mem_Icc_zero_half
          (x := -(2 / 3) * s) ⟨by linarith, by linarith⟩
      linarith
  refine ⟨⟨v, mem_sphere_zero_iff_norm.mpr hv_norm⟩, ?_, ?_,
    fun hdense ↦ let ⟨y, hy, hyd⟩ := hdense ![0, 1 / 2]; by linarith [hfar y hy], ![0, 1 / 2], hfar⟩
  · intro i; fin_cases i
    · change |2 / Real.sqrt 13| ≤ |3 / Real.sqrt 13|
      rw [abs_of_pos (by positivity), abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_right (by norm_num) hs13.le
    · exact le_rfl
  · rw [isTorusDeltaDense_iff_Ico]; intro x hx
    set r : ℝ := x 0; have hr0 : 0 ≤ r := (hx 0).1; have hr1 : r < 1 := (hx 0).2
    have hcheck : ∀ m k : ℤ, (-1 ≤ (m : ℝ) ∧ (m : ℝ) ≤ 1) →
        |(m : ℝ) * (2 / 3) - r - (k : ℝ)| < 19 / 100 →
        ∃ y ∈ discreteFlowSet v (1 : ℕ), torusSupNorm (y - x) < 19 / 100 := fun m k hm hlt ↦
      ⟨fun i : Fin 1 ↦ (m : ℝ) * (v i.castSucc / v (Fin.last 1)), ⟨m, by simpa using hm, rfl⟩,
        (torusSupNorm_lt_iff (by norm_num)).mpr fun i ↦ by
          rw [Fin.eq_zero i]
          simpa [Pi.sub_apply, hratio, r] using (Real.distToInt_le_abs_sub_int _ k).trans_lt hlt⟩
    by_cases h1 : r < 1 / 6
    · exact hcheck 0 0 (by norm_num) (by rw [abs_lt]; constructor <;> linarith)
    · by_cases h2 : r ≤ 1 / 2
      · exact hcheck (-1) (-1) (by norm_num) (by
          rw [abs_lt]; constructor <;> push_cast <;> linarith)
      · by_cases h3 : r ≤ 5 / 6
        · exact hcheck 1 0 (by norm_num) (by rw [abs_lt]; constructor <;> push_cast <;> linarith)
        · exact hcheck 0 (-1) (by norm_num) (by
            rw [abs_lt]; constructor <;> push_cast <;> linarith)

/-- Sharp repaired discrete-to-continuous transfer in exact `|u (Fin.last d)|⁻¹` form: if
`discreteFlowSet u S` is `δ`-dense in the `d`-torus and `u (Fin.last d) ≠ 0`, then
`linearFlowSet u ((S + 1 / 2) / |u (Fin.last d)|)` is `δ`-dense in the `(d + 1)`-torus. -/
theorem isTorusDeltaDense_linearFlowSet_of_discreteFlowSet_div {d : ℕ} {δ S : ℝ} (hδ : 0 < δ)
    {u : EuclideanSpace ℝ (Fin (d + 1))} (hu : u (Fin.last d) ≠ 0)
    (hdisc : IsTorusDeltaDense (discreteFlowSet u S) δ) :
    IsTorusDeltaDense (linearFlowSet u ((S + 1 / 2) / |u (Fin.last d)|)) δ := by
  intro x
  set σ : ℝ := x (Fin.last d) - (round (x (Fin.last d)) : ℝ)
  let x' : Fin d → ℝ := fun i ↦ x i.castSucc - σ * (u i.castSucc / u (Fin.last d))
  obtain ⟨_, ⟨m, hm, rfl⟩, hyd⟩ := hdisc x'
  set t : ℝ := ((m : ℝ) + σ) / u (Fin.last d)
  have ht_abs : |t| ≤ (S + 1 / 2) / |u (Fin.last d)| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right
      ((abs_add_le (m : ℝ) σ).trans (add_le_add (abs_le.mpr hm) (abs_sub_round _))) (abs_nonneg _)
  refine ⟨fun i ↦ t * u i, ⟨t, abs_le.mp ht_abs, rfl⟩, (torusSupNorm_lt_iff hδ).mpr fun j ↦ ?_⟩
  refine Fin.lastCases ?_ (fun i ↦ ?_) j
  · have hlast : t * u (Fin.last d) - x (Fin.last d) = ((m - round (x (Fin.last d)) : ℤ) : ℝ) := by
      simp only [t, σ, div_mul_cancel₀ _ hu, Int.cast_sub]; ring
    rw [Pi.sub_apply, hlast, Real.distToInt_intCast]; exact hδ
  · have hcoord : t * u i.castSucc - x i.castSucc =
        (m : ℝ) * (u i.castSucc / u (Fin.last d)) - x' i := by simp only [t, x']; ring
    rw [Pi.sub_apply, hcoord]; exact (distToInt_le_torusSupNorm _ i).trans_lt hyd

/-- Sharp repaired discrete-to-continuous transfer on the unit sphere: if `u ∈ S^d` has
`|u (Fin.last d)|` maximal among its coordinates and `discreteFlowSet u S` is `δ`-dense, then
`linearFlowSet u (√(d + 1) * (S + 1 / 2))` is `δ`-dense. -/
theorem isTorusDeltaDense_linearFlowSet_of_discreteFlowSet {d : ℕ} {δ S : ℝ} (hδ : 0 < δ)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hmax : ∀ i : Fin (d + 1), |(u : EuclideanSpace ℝ (Fin (d + 1))) i| ≤
      |(u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)|)
    (hdisc : IsTorusDeltaDense (discreteFlowSet (u : EuclideanSpace ℝ (Fin (d + 1))) S) δ) :
    IsTorusDeltaDense
      (linearFlowSet (u : EuclideanSpace ℝ (Fin (d + 1)))
        (Real.sqrt ((d : ℝ) + 1) * (S + 1 / 2))) δ := by
  have hinv := inv_sqrt_le_abs_last_of_mem_sphere hmax
  have hu_pos : 0 < |u.1 (Fin.last d)| := lt_of_lt_of_le (by positivity) hinv
  have hS_nonneg : 0 ≤ S := by obtain ⟨_, ⟨m, hm, _⟩, _⟩ := hdisc 0; linarith [hm.1, hm.2]
  have hT_le : (S + 1 / 2) / |u.1 (Fin.last d)| ≤ Real.sqrt ((d : ℝ) + 1) * (S + 1 / 2) := by
    rw [div_le_iff₀ hu_pos]
    have hmul : 1 ≤ Real.sqrt ((d : ℝ) + 1) * |u.1 (Fin.last d)| := by
      simpa [mul_comm] using
        (div_le_iff₀ (show 0 < Real.sqrt ((d : ℝ) + 1) by positivity)).mp hinv
    nlinarith
  exact (isTorusDeltaDense_linearFlowSet_of_discreteFlowSet_div hδ (abs_pos.mp hu_pos) hdisc)
    |>.mono_set (linearFlowSet_mono _ hT_le)

/-! ### Cassels' Inhomogeneous Transference Theorem (Matrix Form) -/

/-- Matrix supremum-norm instantiation of Cassels' inhomogeneous transference theorem: for
`N, M ≥ 1`, `L : Matrix (Fin N) (Fin M) ℝ`, and `0 < C, X`, if every nonzero `x : Fin M → ℤ`
with `∀ j, |(x j : ℝ)| < X` satisfies `C ≤ torusSupNorm (L.mulVec (fun j ↦ (x j : ℝ)))`, then
for every `α : Fin N → ℝ` there exists `x : Fin M → ℤ` with
`torusSupNorm (L.mulVec (fun j ↦ (x j : ℝ)) - α) ≤ ((h : ℝ) + 1) / 2 * C` and
`‖fun j ↦ (x j : ℝ)‖ ≤ ((h : ℝ) + 1) / 2 * X`, where
`h = ⌊X ^ (-(M : ℝ)) * C ^ (-(N : ℝ))⌋₊`. -/
theorem cassels_transference_paper {N M : ℕ} (hN : 1 ≤ N) (hM : 1 ≤ M)
    (L : Matrix (Fin N) (Fin M) ℝ) {C X : ℝ} (hC : 0 < C) (hX : 0 < X)
    (hL : ∀ x : Fin M → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      C ≤ torusSupNorm (L.mulVec fun j ↦ (x j : ℝ)))
    (α : Fin N → ℝ) :
    ∃ x : Fin M → ℤ,
      torusSupNorm (L.mulVec (fun j ↦ (x j : ℝ)) - α) ≤
        ((⌊X ^ (-(M : ℝ)) * C ^ (-(N : ℝ))⌋₊ : ℝ) + 1) / 2 * C ∧
      ‖fun j ↦ (x j : ℝ)‖ ≤
        ((⌊X ^ (-(M : ℝ)) * C ^ (-(N : ℝ))⌋₊ : ℝ) + 1) / 2 * X := by
  have _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have hhom : ∀ x : Fin M → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i : Fin N, C ≤ Real.distToInt (∑ j, L i j * (x j : ℝ)) := fun x hx0 hxX ↦ by
    by_contra hall; push Not at hall
    exact not_lt_of_ge (hL x hx0 hxX) <|
      (torusSupNorm_lt_iff hC).mpr fun i ↦ by simpa [Matrix.mulVec, dotProduct] using hall i
  obtain ⟨x, hx₁, hx₂⟩ := L.exists_int_distToInt_sub_le_of_homogeneous_ge hC hX hhom α
  have hh : ⌊(X ^ Fintype.card (Fin M) * C ^ Fintype.card (Fin N))⁻¹⌋₊ =
      ⌊X ^ (-(M : ℝ)) * C ^ (-(N : ℝ))⌋₊ := by
    simpa only [Fintype.card_fin] using
      Matrix.floor_inv_pow_mul_pow_eq_rpow_neg (ι := Fin N) (κ := Fin M) hC hX
  rw [hh] at hx₁ hx₂
  exact ⟨x,
    (torusSupNorm_le_iff (by positivity)).mpr fun i ↦ by
      simpa [Pi.sub_apply, Matrix.mulVec, dotProduct] using hx₁ i,
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ by
      simpa [Real.norm_eq_abs] using hx₂ j⟩

/-! ### Quantitative Torus Density from Homogeneous Diophantine Lower Bounds -/

/-- If `u ∈ S^d` (`d ≥ 1`) has `|u (Fin.last d)|` maximal and every nonzero integer `m` with
`|m| < δ⁻¹ * S ^ (1 - 1 / d)` satisfies `S ^ (-1 / d) ≤ Real.distToInt (m * u_i / u_{d+1})` for
some `i : Fin d`, then `linearFlowSet u (√(d + 1) * S)` is `δ`-dense in the `(d + 1)`-torus. -/
theorem isTorusDeltaDense_linearFlowSet_of_diophantine {d : ℕ} (hd : 1 ≤ d) {δ : ℝ} (hδ : 0 < δ)
    {S : ℕ} (hS : 1 ≤ S)
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1}
    (hmax : ∀ i : Fin (d + 1), |(u : EuclideanSpace ℝ (Fin (d + 1))) i| ≤
      |(u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)|)
    (hdioph : ∀ m : ℤ, m ≠ 0 → |(m : ℝ)| < δ⁻¹ * (S : ℝ) ^ (1 - 1 / (d : ℝ)) →
      ∃ i : Fin d, (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) ≤
        Real.distToInt ((m : ℝ) * ((u : EuclideanSpace ℝ (Fin (d + 1))) i.castSucc /
          (u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)))) :
    IsTorusDeltaDense
      (linearFlowSet (u : EuclideanSpace ℝ (Fin (d + 1))) (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)))
      δ := by
  set uE : EuclideanSpace ℝ (Fin (d + 1)) := u.1
  by_cases hδ_half : (1 / 2 : ℝ) < δ
  · intro x
    refine ⟨fun i ↦ (0 : ℝ) * uE i, ⟨0, ⟨neg_nonpos.mpr (by positivity), by positivity⟩, rfl⟩, ?_⟩
    rw [show (fun i ↦ (0 : ℝ) * uE i) - x = -x by ext i; simp, torusSupNorm_neg]
    exact (torusSupNorm_le_half x).trans_lt hδ_half
  push Not at hδ_half
  have hS_ge2 : 2 ≤ S := by
    by_contra hlt
    have hS1 : S = 1 := by omega
    subst hS1
    have h1lt : |((1 : ℤ) : ℝ)| < δ⁻¹ * ((1 : ℕ) : ℝ) ^ (1 - 1 / (d : ℝ)) := by
      rw [Nat.cast_one, Real.one_rpow, mul_one, Int.cast_one, abs_one]
      have : (2 : ℝ) ≤ δ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hδ]; linarith
      linarith
    obtain ⟨i, hi⟩ := hdioph 1 one_ne_zero h1lt; rw [Nat.cast_one, Real.one_rpow] at hi
    linarith [Real.distToInt_le_half ((1 : ℝ) * (uE i.castSucc / uE (Fin.last d)))]
  have _ : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_gt1 : (1 : ℝ) < (S : ℝ) := by exact_mod_cast (by omega : 1 < S)
  have hS_pos : (0 : ℝ) < (S : ℝ) := zero_lt_one.trans hS_gt1
  set C : ℝ := (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ))
  set X : ℝ := δ⁻¹ * (S : ℝ) ^ (1 - 1 / (d : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos hS_pos _
  have hC_lt1 : C < 1 := Real.rpow_lt_one_of_one_lt_of_neg hS_gt1
    (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos hd_pos))
  have hX_pos : 0 < X := mul_pos (inv_pos.mpr hδ) (Real.rpow_pos_of_pos hS_pos _)
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ uE i.castSucc / uE (Fin.last d)
  have hA : ∀ x : Fin 1 → ℤ, x ≠ 0 → (∀ j, |(x j : ℝ)| < X) →
      ∃ i : Fin d, C ≤ Real.distToInt (∑ j, A i j * (x j : ℝ)) := fun x hx0 hxX ↦ by
    obtain ⟨i, hi⟩ := hdioph (x 0) (fun h0 ↦ hx0 (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0))
      (hxX 0)
    exact ⟨i, by simpa [A, Fin.sum_univ_one, mul_comm] using hi⟩
  have hCd : C ^ d = (S : ℝ)⁻¹ := by
    dsimp only [C]; rw [← Real.rpow_natCast, ← Real.rpow_mul hS_pos.le,
      div_mul_cancel₀ _ hd_pos.ne', Real.rpow_neg_one]
  have hXCd : X * C ^ d = δ⁻¹ * C := by
    rw [hCd]; dsimp only [X, C]
    rw [mul_assoc, ← Real.rpow_neg_one (S : ℝ), ← Real.rpow_add hS_pos]; congr 2; ring
  set h : ℕ := ⌊(X ^ Fintype.card (Fin 1) * C ^ Fintype.card (Fin d))⁻¹⌋₊
  have hh_le : ((h : ℝ) + 1) / 2 ≤ (X * C ^ d)⁻¹ := by
    have hfl : (h : ℝ) ≤ (X * C ^ d)⁻¹ := by
      simpa [h, Fintype.card_fin] using
        Nat.floor_le (show 0 ≤ (X ^ Fintype.card (Fin 1) * C ^ Fintype.card (Fin d))⁻¹ by
          positivity)
    have h1 : (1 : ℝ) ≤ (h : ℝ) :=
      Nat.one_le_cast.mpr (A.one_le_floor_inv_pow_mul_pow_of_homogeneous_ge hC_pos hC_lt1 hX_pos hA)
    linarith
  have hC'_le : ((h : ℝ) + 1) / 2 * C ≤ δ := calc
    ((h : ℝ) + 1) / 2 * C ≤ (X * C ^ d)⁻¹ * C := mul_le_mul_of_nonneg_right hh_le hC_pos.le
    _ = (δ⁻¹ * C)⁻¹ * C := by rw [hXCd]
    _ = δ := by field_simp [hδ.ne', hC_pos.ne']
  have hX'_le : ((h : ℝ) + 1) / 2 * X ≤ (S : ℝ) := calc
    ((h : ℝ) + 1) / 2 * X ≤ (X * C ^ d)⁻¹ * X := mul_le_mul_of_nonneg_right hh_le hX_pos.le
    _ = (C ^ d)⁻¹ := by field_simp [hX_pos.ne', (pow_pos hC_pos d).ne']
    _ = (S : ℝ) := by rw [hCd, inv_inv]
  have hdisc : IsTorusDeltaDense (discreteFlowSet uE ((S - 1 : ℕ) : ℝ)) δ := by
    intro α
    obtain ⟨x, hx₁, hx₂⟩ := A.exists_int_distToInt_sub_lt_of_homogeneous_ge hC_pos hX_pos hA α
    set m : ℤ := x 0
    have hm_int : |m| < (S : ℤ) := by exact_mod_cast (hx₂ 0).trans_le hX'_le
    have hm_le : -((S - 1 : ℕ) : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ ((S - 1 : ℕ) : ℝ) := by
      rw [← abs_le]; exact_mod_cast (show |m| ≤ ((S - 1 : ℕ) : ℤ) by omega)
    refine ⟨fun i : Fin d ↦ (m : ℝ) * (uE i.castSucc / uE (Fin.last d)), ⟨m, hm_le, rfl⟩,
      (torusSupNorm_lt_iff hδ).mpr fun i ↦ ?_⟩
    simpa [A, Fin.sum_univ_one, m, mul_comm, Pi.sub_apply] using (hx₁ i).trans_le hC'_le
  have hT_le : Real.sqrt ((d : ℝ) + 1) * (((S - 1 : ℕ) : ℝ) + 1 / 2) ≤
      Real.sqrt ((d : ℝ) + 1) * (S : ℝ) := by
    have : ((S - 1 : ℕ) : ℝ) + 1 = (S : ℝ) := by exact_mod_cast Nat.sub_add_cancel hS
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  exact (isTorusDeltaDense_linearFlowSet_of_discreteFlowSet hδ hmax hdisc).mono_set
    (linearFlowSet_mono _ hT_le)

/-! ### Projective Diophantine Obstruction to Torus $\delta$-Density -/

private lemma exists_int_vec_of_not_isTorusDeltaDense_of_last_max {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (hmax : ∀ i : Fin (d + 1), |(u : EuclideanSpace ℝ (Fin (d + 1))) i| ≤
      |(u : EuclideanSpace ℝ (Fin (d + 1))) (Fin.last d)|)
    {S : ℕ} (hS : ((d : ℝ) + 1) ^ ((d : ℝ) / 2) < (S : ℝ))
    (hnot : ¬ IsTorusDeltaDense
      (linearFlowSet (u : EuclideanSpace ℝ (Fin (d + 1))) (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)))
      δ) :
    ∃ (q : Fin (d + 1) → ℤ) (hq : WithLp.toLp 2 (fun i ↦ (q i : ℝ)) ≠ 0),
      q ≠ 0 ∧
      ‖fun i ↦ (q i : ℝ)‖ < (S : ℝ) ^ (1 - 1 / (d : ℝ)) / δ ∧
      Projectivization.sineDist
        (Projectivization.mk ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (ne_zero_of_mem_unit_sphere u))
        (Projectivization.mk ℝ (WithLp.toLp 2 (fun i ↦ (q i : ℝ))) hq) <
        ((d : ℝ) + 1) / (‖fun i ↦ (q i : ℝ)‖ * (S : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
  set uE : EuclideanSpace ℝ (Fin (d + 1)) := u.1
  set uL : ℝ := uE (Fin.last d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_gt1 : (1 : ℝ) < (d : ℝ) + 1 := by linarith
  have hS_gt1 : (1 : ℝ) < (S : ℝ) := (Real.one_lt_rpow hd1_gt1 (by positivity)).trans hS
  have hS_pos : (0 : ℝ) < (S : ℝ) := zero_lt_one.trans hS_gt1
  have hcontra : ∃ m : ℤ, m ≠ 0 ∧ |(m : ℝ)| < δ⁻¹ * (S : ℝ) ^ (1 - 1 / (d : ℝ)) ∧
      ∀ i : Fin d, Real.distToInt ((m : ℝ) * (uE i.castSucc / uL)) <
        (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    by_contra h; push Not at h
    exact hnot (isTorusDeltaDense_linearFlowSet_of_diophantine hd hδ
      (by exact_mod_cast hS_gt1.le) hmax h)
  obtain ⟨m, hm0, hm_lt, hm_dist⟩ := hcontra
  have huL_ge : 1 / Real.sqrt ((d : ℝ) + 1) ≤ |uL| := inv_sqrt_le_abs_last_of_mem_sphere hmax
  have huL_pos : 0 < |uL| := lt_of_lt_of_le (by positivity) huL_ge
  have huL_ne : uL ≠ 0 := abs_pos.mp huL_pos
  have huL_le1 : |uL| ≤ 1 := by
    simpa [uL, uE, Real.norm_eq_abs, norm_eq_of_mem_sphere u] using
      PiLp.norm_apply_le uE (Fin.last d)
  choose qHead hqHead using fun i : Fin d ↦
    Real.exists_int_abs_sub_eq_distToInt ((m : ℝ) * (uE i.castSucc / uL))
  let q : Fin (d + 1) → ℤ := Fin.snoc qHead m
  let qR : Fin (d + 1) → ℝ := fun i ↦ (q i : ℝ)
  let qE : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 qR
  have hq_ne : q ≠ 0 := fun h0 ↦ hm0 (by simpa [q] using congrFun h0 (Fin.last d))
  have hqE_ne : qE ≠ 0 := fun h0 ↦ hm0 <| by
    simpa [qE, qR, q] using congrArg (fun v : EuclideanSpace ℝ (Fin (d + 1)) ↦ v (Fin.last d)) h0
  let a : EuclideanSpace ℝ (Fin (d + 1)) := (m : ℝ) • uE
  let b : EuclideanSpace ℝ (Fin (d + 1)) := uL • qE
  have hdiff_sharp : ∀ j : Fin (d + 1), |(a - b) j| < |uL| * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    intro j; refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · rw [show (a - b) (Fin.last d) = 0 by
        simp only [a, b, qE, qR, q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.snoc_last, uL]; ring, abs_zero]
      exact mul_pos huL_pos (Real.rpow_pos_of_pos hS_pos _)
    · rw [show (a - b) i.castSucc = uL * ((m : ℝ) * (uE i.castSucc / uL) - (qHead i : ℝ)) by
        simp only [a, b, qE, qR, q, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          Fin.snoc_castSucc]; field_simp [huL_ne], abs_mul, hqHead i]
      exact mul_lt_mul_of_pos_left (hm_dist i) huL_pos
  have hSneg_lt1 : (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hS_gt1
    (by rw [neg_div]; exact neg_lt_zero.mpr (div_pos one_pos hd_pos))
  have hq_norm_eq : ‖qR‖ = |(m : ℝ)| := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ ?_)
      (by simpa [qR, q, Real.norm_eq_abs] using norm_le_pi_norm qR (Fin.last d))
    have hj : |uL| * |qR j| < |uL| * (|(m : ℝ)| + (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := calc
      |uL| * |qR j| = |a j - (a - b) j| := by simp [b, qE, abs_mul, PiLp.sub_apply]
      _ ≤ |a j| + |(a - b) j| := abs_sub _ _
      _ < |(m : ℝ)| * |uE j| + |uL| * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
          have : |a j| = |(m : ℝ)| * |uE j| := by simp [a, abs_mul]
          linarith [hdiff_sharp j]
      _ ≤ |(m : ℝ)| * |uL| + |uL| * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)) le_rfl
      _ = |uL| * (|(m : ℝ)| + (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) := by ring
    have hj_lt : |(q j : ℝ)| < |(m : ℝ)| + 1 :=
      (lt_of_mul_lt_mul_left hj huL_pos.le).trans (by linarith)
    have hj_int : |q j| < |m| + 1 := by exact_mod_cast hj_lt
    simpa [qR, Real.norm_eq_abs] using (show |(q j : ℝ)| ≤ |(m : ℝ)| by exact_mod_cast (by omega))
  have hq_norm_pos : 0 < ‖qR‖ := by rw [hq_norm_eq, abs_pos]; exact_mod_cast hm0
  have ha_ne : a ≠ 0 := smul_ne_zero (by exact_mod_cast hm0) (ne_zero_of_mem_unit_sphere u)
  have hb_ne : b ≠ 0 := smul_ne_zero huL_ne hqE_ne
  have hsqrt_pos : 0 < Real.sqrt ((d : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hmin_ge : ‖qR‖ / Real.sqrt ((d : ℝ) + 1) ≤ min ‖a‖ ‖b‖ := by
    refine le_min ?_ ?_
    · rw [show ‖a‖ = ‖qR‖ by
        simp [a, uE, norm_smul, Real.norm_eq_abs, norm_eq_of_mem_sphere u, hq_norm_eq]]
      exact div_le_self (norm_nonneg _)
        ((Real.le_sqrt zero_le_one (by positivity)).mpr (by linarith))
    · have hqR_le_qE : ‖qR‖ ≤ ‖qE‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg qE)).mpr fun j ↦ PiLp.norm_apply_le qE j
      calc ‖qR‖ / Real.sqrt ((d : ℝ) + 1) = (1 / Real.sqrt ((d : ℝ) + 1)) * ‖qR‖ := by ring
        _ ≤ |uL| * ‖qE‖ := mul_le_mul huL_ge hqR_le_qE (norm_nonneg _) huL_pos.le
        _ = ‖b‖ := by simp [b, norm_smul, Real.norm_eq_abs]
  have hsub_lt : ‖a - b‖ < Real.sqrt ((d : ℝ) + 1) * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := by
    rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
      mul_pow, Real.sq_sqrt (by positivity)]
    have hsum_lt : ∑ j : Fin (d + 1), ((a - b) j) ^ 2 <
        ∑ _j : Fin (d + 1), ((S : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) ^ 2 :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ by
        rw [← sq_abs]
        refine pow_lt_pow_left₀ ((hdiff_sharp j).trans_le ?_) (abs_nonneg _) two_ne_zero
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right huL_le1 (Real.rpow_pos_of_pos hS_pos _).le
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum_lt
  refine ⟨q, hqE_ne, hq_ne, by rw [hq_norm_eq, div_eq_inv_mul]; exact hm_lt, ?_⟩
  let pU := Projectivization.mk ℝ uE (ne_zero_of_mem_unit_sphere u)
  let pQ := Projectivization.mk ℝ qE hqE_ne
  have hmul_lt : (‖qR‖ / Real.sqrt ((d : ℝ) + 1)) * pU.sineDist pQ <
      Real.sqrt ((d : ℝ) + 1) * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := calc
    (‖qR‖ / Real.sqrt ((d : ℝ) + 1)) * pU.sineDist pQ
        ≤ min ‖a‖ ‖b‖ * (Projectivization.mk ℝ a ha_ne).sineDist
            (Projectivization.mk ℝ b hb_ne) := by
          rw [(Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨(m : ℝ), rfl⟩,
            (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨uL, rfl⟩]
          exact mul_le_mul_of_nonneg_right hmin_ge (Projectivization.sineDist_nonneg _ _)
    _ ≤ ‖a - b‖ := Projectivization.min_norm_mul_sineDist_le_norm_sub ha_ne hb_ne
    _ < Real.sqrt ((d : ℝ) + 1) * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ)) := hsub_lt
  have hrhs : (Real.sqrt ((d : ℝ) + 1) * (S : ℝ) ^ (-(1 : ℝ) / (d : ℝ))) /
      (‖qR‖ / Real.sqrt ((d : ℝ) + 1)) =
      ((d : ℝ) + 1) / (‖qR‖ * (S : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
    rw [neg_div, Real.rpow_neg hS_pos.le]
    have hsq := Real.mul_self_sqrt (show (0 : ℝ) ≤ (d : ℝ) + 1 by positivity)
    field_simp [hsqrt_pos.ne', hq_norm_pos.ne', (Real.rpow_pos_of_pos hS_pos _).ne']; linarith
  rw [← hrhs, lt_div_iff₀ (div_pos hq_norm_pos hsqrt_pos), mul_comm]; exact hmul_lt

private noncomputable def coordSwapIso {n : ℕ} (e : Fin n ≃ Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  { toFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (e i)
    invFun := fun v ↦ WithLp.toLp 2 fun i ↦ v (e.symm i)
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    left_inv := fun v ↦ by ext i; simp
    right_inv := fun v ↦ by ext i; simp
    norm_map' := fun v ↦ by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]; exact Equiv.sum_comp e fun i ↦ (v i) ^ 2 }

private lemma pi_norm_comp_equiv {n : ℕ} (e : Fin n ≃ Fin n) (x : Fin n → ℝ) : ‖x ∘ e‖ = ‖x‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ norm_le_pi_norm x (e i))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
      simpa [Function.comp_apply] using norm_le_pi_norm (x ∘ e) (e.symm i))

/-- **Projective Diophantine obstruction to torus `δ`-density**: let `d ≥ 1`, `δ > 0`, `u ∈ S^d`,
and `S : ℕ` with `(d + 1) ^ (d / 2) < S`. If `linearFlowSet u (√(d + 1) * S)` is not `δ`-dense
in the `(d + 1)`-torus, then there exists a nonzero integer vector `q : Fin (d + 1) → ℤ` such that
`‖q‖_∞ < S ^ (1 - 1 / d) / δ` and
`Projectivization.sineDist [u] [q] < (d + 1) / (‖q‖_∞ * S ^ (1 / d))`. -/
theorem exists_int_vec_of_not_isTorusDeltaDense_linearFlowSet {d : ℕ} (hd : 1 ≤ d)
    {δ : ℝ} (hδ : 0 < δ)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    {S : ℕ} (hS : ((d : ℝ) + 1) ^ ((d : ℝ) / 2) < (S : ℝ))
    (hnot : ¬ IsTorusDeltaDense
      (linearFlowSet (u : EuclideanSpace ℝ (Fin (d + 1))) (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)))
      δ) :
    ∃ (q : Fin (d + 1) → ℤ) (hq : WithLp.toLp 2 (fun i ↦ (q i : ℝ)) ≠ 0),
      q ≠ 0 ∧
      ‖fun i ↦ (q i : ℝ)‖ < (S : ℝ) ^ (1 - 1 / (d : ℝ)) / δ ∧
      Projectivization.sineDist
        (Projectivization.mk ℝ (u : EuclideanSpace ℝ (Fin (d + 1))) (ne_zero_of_mem_unit_sphere u))
        (Projectivization.mk ℝ (WithLp.toLp 2 (fun i ↦ (q i : ℝ))) hq) <
        ((d : ℝ) + 1) / (‖fun i ↦ (q i : ℝ)‖ * (S : ℝ) ^ ((1 : ℝ) / (d : ℝ))) := by
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (d + 1)))
    (fun j ↦ |(u : EuclideanSpace ℝ (Fin (d + 1))) j|) Finset.univ_nonempty
  let e : Fin (d + 1) ≃ Fin (d + 1) := Equiv.swap j₀ (Fin.last d)
  let Φ := coordSwapIso e
  let u' : Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    ⟨Φ u.1, by rw [mem_sphere_zero_iff_norm, Φ.norm_map, norm_eq_of_mem_sphere u]⟩
  have hmax' : ∀ i : Fin (d + 1), |u'.1 i| ≤ |u'.1 (Fin.last d)| := fun i ↦ by
    change |u.1 (e i)| ≤ |u.1 (e (Fin.last d))|
    rw [show e (Fin.last d) = j₀ from Equiv.swap_apply_right j₀ (Fin.last d)]
    exact hj₀ (e i) (Finset.mem_univ _)
  have hnot' : ¬ IsTorusDeltaDense (linearFlowSet u'.1 (Real.sqrt ((d : ℝ) + 1) * (S : ℝ))) δ := by
    have hflow : linearFlowSet u'.1 (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)) =
        (fun y : Fin (d + 1) → ℝ ↦ y ∘ e) ''
          linearFlowSet u.1 (Real.sqrt ((d : ℝ) + 1) * (S : ℝ)) := by
      ext y; simp only [mem_linearFlowSet_iff, Set.mem_image]
      exact ⟨fun ⟨t, ht, hy⟩ ↦ ⟨fun i ↦ t * u.1 i, ⟨t, ht, rfl⟩, hy.symm⟩,
        fun ⟨_, ⟨t, ht, rfl⟩, hy⟩ ↦ ⟨t, ht, hy.symm⟩⟩
    rwa [hflow, isTorusDeltaDense_image_comp_equiv]
  obtain ⟨q', hq'E, hq'_ne, hq'_norm, hq'_dist⟩ :=
    exists_int_vec_of_not_isTorusDeltaDense_of_last_max hd hδ u' hmax' hS hnot'
  let q : Fin (d + 1) → ℤ := q' ∘ e
  have hq_ne : q ≠ 0 := fun h0 ↦ hq'_ne <| funext fun i ↦ by simpa [q] using congrFun h0 (e.symm i)
  have hqE_eq : WithLp.toLp 2 (fun i ↦ (q i : ℝ)) = Φ (WithLp.toLp 2 (fun i ↦ (q' i : ℝ))) := rfl
  have hqE_ne : WithLp.toLp 2 (fun i ↦ (q i : ℝ)) ≠ 0 := by
    rw [hqE_eq]; exact map_zero Φ ▸ Φ.injective.ne hq'E
  have hu_eq : u.1 = Φ u'.1 := by ext i; change u.1 i = u.1 (e (e i)); simp [e]
  have hnorm_eq : ‖fun i ↦ (q i : ℝ)‖ = ‖fun i ↦ (q' i : ℝ)‖ :=
    pi_norm_comp_equiv e (fun i ↦ (q' i : ℝ))
  have hdist_eq :
      (Projectivization.mk ℝ u.1 (ne_zero_of_mem_unit_sphere u)).sineDist
        (Projectivization.mk ℝ (WithLp.toLp 2 (fun i ↦ (q i : ℝ))) hqE_ne) =
      (Projectivization.mk ℝ u'.1 (ne_zero_of_mem_unit_sphere u')).sineDist
        (Projectivization.mk ℝ (WithLp.toLp 2 (fun i ↦ (q' i : ℝ))) hq'E) := by
    have hmap := Projectivization.sineDist_linearIsometryEquiv Φ
      (Projectivization.mk ℝ u'.1 (ne_zero_of_mem_unit_sphere u'))
      (Projectivization.mk ℝ (WithLp.toLp 2 (fun i ↦ (q' i : ℝ))) hq'E)
    simp only [Projectivization.map_mk] at hmap; convert hmap using 2
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa using hu_eq.symm⟩
    · exact (Projectivization.mk_eq_mk_iff' ℝ _ _ _ _).mpr ⟨1, by simpa using hqE_eq.symm⟩
  exact ⟨q, hqE_ne, hq_ne, by rwa [hnorm_eq], by rwa [hdist_eq, hnorm_eq]⟩

/-! ### Non-Vacuity and Sharpness Witnesses -/

/-- Domain-authentic positive and negative witnesses on `ℝ^2` and `ℝ^1` exercising
`IsTorusDeltaDense`, `linearFlowSet`, `discreteFlowSet`, the repaired discrete-to-continuous
transfer, and the projective Diophantine obstruction. -/
theorem exists_torusDeltaDense_witnesses :
    (∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      IsTorusDeltaDense (linearFlowSet u.1 (Real.sqrt ((1 : ℝ) + 1) * (1 + 1 / 2))) (19 / 100) ∧
      ¬ IsTorusDeltaDense (linearFlowSet u.1 (Real.sqrt ((1 : ℝ) + 1) * (1 : ℕ))) (19 / 100)) ∧
    (∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ((1 : ℝ) + 1) ^ ((1 : ℝ) / 2) < ((2 : ℕ) : ℝ) ∧
      ¬ IsTorusDeltaDense (discreteFlowSet u.1 1) (1 / 4) ∧
      ¬ IsTorusDeltaDense (linearFlowSet u.1 (Real.sqrt ((1 : ℝ) + 1) * (2 : ℕ))) (1 / 4)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hmax, hdisc, hnot, -⟩ := lft2_literal_counterexample
    exact ⟨u, by simpa only [Nat.cast_one] using
      isTorusDeltaDense_linearFlowSet_of_discreteFlowSet (by norm_num) hmax hdisc, hnot⟩
  · let e₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₂_norm : ‖e₂‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg e₂) zero_le_one, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two]; simp [e₂]
    refine ⟨⟨e₂, mem_sphere_zero_iff_norm.mpr he₂_norm⟩, ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [show ((1 : ℝ) + 1) ^ ((1 : ℝ) / 2) = Real.sqrt 2 by rw [← Real.sqrt_eq_rpow]; norm_num,
        Nat.cast_ofNat, ← sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num), Real.sq_sqrt (by norm_num)]
      norm_num
    · obtain ⟨_, ⟨m, _, rfl⟩, hyd⟩ := h (fun _ ↦ 1 / 2)
      have h0 := ((torusSupNorm_lt_iff (by norm_num)).mp hyd) 0
      simp only [e₂, Pi.sub_apply, Fin.castSucc_zero, Fin.last, Matrix.cons_val_zero, zero_div,
        mul_zero, zero_sub, Real.distToInt_neg, Real.distToInt_half] at h0; norm_num at h0
    · obtain ⟨_, ⟨t, _, rfl⟩, hyd⟩ := h ![1 / 2, 0]
      have h0 := ((torusSupNorm_lt_iff (by norm_num)).mp hyd) 0
      simp only [e₂, Pi.sub_apply, Matrix.cons_val_zero, mul_zero, zero_sub,
        Real.distToInt_neg, Real.distToInt_half] at h0; norm_num at h0

end Papers.arxiv_2303_14719

end
