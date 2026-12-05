module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: JuAe Song, "$\boldsymbol{T}$-algebra
   homomorphisms between rational function semifields of tropical curves", arXiv:2304.03508,
   https://arxiv.org/abs/2304.03508. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03508.LevelSets

/-!
# Ray Level Sets, Fiber Coverage, Continuity, and Surjectivity of $\varphi$

Formalization of Claims 3.14, 3.15, 3.16, 3.17, and 3.18 of JuAe Song, *$\boldsymbol{T}$-algebra
homomorphisms between rational function semifields of tropical curves* (`arXiv:2304.03508`):

1. **Ray fiber level sets (`cl12`, `cl13`)**:
   - `mem_maxPrimeFinite_ray_subset` and `ray_subset_maxPrimeFinite`: Identification of
     $\mathrm{Max}'_z$ along a ray $(y, x)$ with the
     $\mathrm{dist}(y, z)$ level set of
     $\psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}$.
2. **Global coverage of $\Gamma_2$ (`cl7`, `cl10`, `cl14`)**:
   - `maxPrimeInfty_subset_inftyPoints`:
     $\mathrm{Max}'_x \subset \Gamma_{2\infty}$ for $x \in \Gamma_{1\infty}$.
   - `finitePoints_subset_iUnion_maxPrimeFinite`:
     $\bigcup_{x \in \Gamma_1 \setminus \Gamma_{1\infty}} \mathrm{Max}'_x \supset
     \Gamma_2 \setminus \Gamma_{2\infty}$.
   - `iUnion_maxPrime_eq_univ`:
     $\bigcup_{x \in \Gamma_1} \mathrm{Max}'_x = \Gamma_2$.
3. **Induced map $\varphi : \Gamma_2 \to \Gamma_1$**:
   - `constructedFun`: Well-defined map sending $x' \in \mathrm{Max}'_x$ to $x$.
   - `surjective_constructedFun` and `continuous_constructedFun`: Surjectivity and continuity
     of $\varphi : \Gamma_2 \to \Gamma_1$.

## Main declarations

- `mem_maxPrimeFinite_ray_subset`, `ray_subset_maxPrimeFinite`
- `maxPrimeInfty_subset_inftyPoints`, `finitePoints_subset_iUnion_maxPrimeFinite`,
  `iUnion_maxPrime_eq_univ`
- `constructedFun`, `mem_maxPrime_constructedFun`, `constructedFun_eq_of_mem_maxPrime`,
  `constructedFun_eq_iff`, `surjective_constructedFun`, `continuous_constructedFun`

## Source correspondence

- `main.tex` (`arXiv:2304.03508`):
  - `\label{cl12}`: `mem_maxPrimeFinite_ray_subset`.
  - `\label{cl13}`: `ray_subset_maxPrimeFinite`.
  - `\label{cl7}`: `maxPrimeInfty_subset_inftyPoints`.
  - `\label{cl10}`: `finitePoints_subset_iUnion_maxPrimeFinite`.
  - `\label{cl14}`: `iUnion_maxPrime_eq_univ`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03508

open MaxTropical MetricGraph Topology Filter

universe u v

private lemma ereal_coe_max (a b : ℝ) :
    max (a : EReal) (b : EReal) = ((max a b : ℝ) : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right (EReal.coe_le_coe_iff.mpr h), max_eq_right h]
  · rw [max_eq_left (EReal.coe_le_coe_iff.mpr h), max_eq_left h]

private lemma eval_cfRayComplement_not_openRaySet (Γ : TropicalCurve.{u})
    (r : Γ.Ray) (t₀ : ℝ) (_ht₀ : 0 < t₀) {q : Γ.graph.Point} (hq : q ∉ Γ.graph.openRaySet r) :
    (cfRayComplement Γ r t₀ _ht₀).eval (.finite q) = 0 := by
  cases q with
  | vertex _ | edge _ _ => simp
  | ray r' t =>
    have hr' : r' ≠ r := fun h ↦ hq ⟨t, by subst h; rfl⟩
    simp [hr']

/-! ### 1. Ray Chip-Firing Identities & Level Sets -/

section RayFibers

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

private lemma cfRayComplement_inv_add_smul_cfPoint_eq (Γ : TropicalCurve.{u})
    (r : Γ.Ray) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hts : t₀ < s) :
    (cfRayComplement Γ r t₀ ht₀)⁻¹ +
      ((ofReal (s - t₀) : TropicalSemifield) •
        cfPoint Γ (Γ.graph.rayMap r s) (s - t₀) (sub_pos.mpr hts)) =
      (cfRayComplement Γ r t₀ ht₀)⁻¹ := by
  have hd : 0 < s - t₀ := sub_pos.mpr hts
  have hne : cfRayComplement Γ r t₀ ht₀ ≠ 0 := cfRayComplement_ne_zero Γ r t₀ ht₀
  apply Rat.ext_of_finite_eval
  intro q
  rw [Rat.eval_add_finite, Rat.eval_inv_finite _ _ hne, Rat.eval_smul_ofReal,
    eval_cfPoint_finite, ← EReal.coe_add, max_eq_left]
  by_cases hq : q ∈ Γ.graph.openRaySet r
  · rcases hq with ⟨t, rfl⟩
    rw [← Γ.graph.rayMap_coe_Ioi r t, eval_cfRayComplement_rayMap_self Γ r t₀ ht₀ t.2.le,
      Γ.graph.dist_rayMap_eq_abs_sub r (ht₀.trans hts).le t.2.le,
      ← EReal.coe_neg, EReal.coe_le_coe_iff]
    rcases le_total t₀ t.1 with h1 | h1
    · rw [max_eq_right (sub_nonneg.mpr h1)]
      rcases le_total s t.1 with hst | hts'
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        rcases min_cases (t.1 - s) (s - t₀) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith
        · rw [hm]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hts')]
        rcases min_cases (-(t.1 - s)) (s - t₀) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith
        · rw [hm]; linarith
    · rw [max_eq_left (sub_nonpos.mpr h1), neg_zero, abs_of_nonpos (by linarith)]
      rcases min_cases (-(t.1 - s)) (s - t₀) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; linarith [t.2]
      · rw [hm]; linarith
  · rw [eval_cfRayComplement_not_openRaySet Γ r t₀ ht₀ hq, neg_zero, ← EReal.coe_zero,
      EReal.coe_le_coe_iff]
    have hle := Γ.graph.le_dist_ray_of_notMem_openRaySet r ⟨s, ht₀.trans hts⟩ hq
    have hle' : s - t₀ ≤ dist (.ray r ⟨s, ht₀.trans hts⟩) q :=
      by linarith [show (⟨s, ht₀.trans hts⟩ : Set.Ioi (0 : ℝ)).1 = s from rfl]
    rw [Γ.graph.rayMap_of_pos r (ht₀.trans hts), min_eq_right hle']
    linarith

private lemma cfRayComplement_add_smul_cfPoint_eq (Γ : TropicalCurve.{u})
    (r : Γ.Ray) {t₀ s : ℝ} (ht₀ : 0 < t₀) (hts : t₀ < s) :
    cfRayComplement Γ r t₀ ht₀ +
        algebraMap TropicalSemifield (Rat Γ) (ofReal (-2 * (s - t₀))) +
      ((ofReal (-(s - t₀)) : TropicalSemifield) •
        cfPoint Γ (Γ.graph.rayMap r s) (s - t₀) (sub_pos.mpr hts)) =
      cfRayComplement Γ r t₀ ht₀ +
        algebraMap TropicalSemifield (Rat Γ) (ofReal (-2 * (s - t₀))) := by
  have hd : 0 < s - t₀ := sub_pos.mpr hts
  apply Rat.ext_of_finite_eval
  intro q
  rw [Rat.eval_add_finite, Rat.eval_add_finite,
    Rat.eval_algebraMap_ofReal, Rat.eval_smul_ofReal,
    eval_cfPoint_finite]
  by_cases hq : q ∈ Γ.graph.openRaySet r
  · rcases hq with ⟨t, rfl⟩
    rw [← Γ.graph.rayMap_coe_Ioi r t, eval_cfRayComplement_rayMap_self Γ r t₀ ht₀ t.2.le,
      Γ.graph.dist_rayMap_eq_abs_sub r (ht₀.trans hts).le t.2.le,
      ereal_coe_max, ← EReal.coe_add, ereal_coe_max, EReal.coe_eq_coe_iff, max_eq_left]
    rcases le_total t₀ t.1 with h1 | h1
    · rw [max_eq_right (sub_nonneg.mpr h1)]
      rcases le_total t.1 s with hts' | hst
      · rw [abs_of_nonpos (sub_nonpos.mpr hts')]
        have hmin_nn : 0 ≤ min (-(t.1 - s)) (s - t₀) := le_min (by linarith) hd.le
        linarith [le_max_left (-(t.1 - t₀)) (-2 * (s - t₀))]
      · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
        rcases min_cases (t.1 - s) (s - t₀) with ⟨hm, _⟩ | ⟨hm, _⟩
        · rw [hm]; linarith [le_max_left (-(t.1 - t₀)) (-2 * (s - t₀))]
        · rw [hm]; linarith [le_max_right (-(t.1 - t₀)) (-2 * (s - t₀))]
    · rw [max_eq_left (sub_nonpos.mpr h1), neg_zero]
      have hmin_nn : 0 ≤ min |t.1 - s| (s - t₀) := le_min (abs_nonneg _) hd.le
      linarith [le_max_left (0 : ℝ) (-2 * (s - t₀))]
  · rw [eval_cfRayComplement_not_openRaySet Γ r t₀ ht₀ hq,
      ← EReal.coe_zero, ereal_coe_max, ← EReal.coe_add, ereal_coe_max,
      EReal.coe_eq_coe_iff, max_eq_left]
    have hle := Γ.graph.le_dist_ray_of_notMem_openRaySet r ⟨s, ht₀.trans hts⟩ hq
    rw [Γ.graph.rayMap_of_pos r (ht₀.trans hts)]
    have hmin_nn : 0 ≤ min (dist (.ray r ⟨s, ht₀.trans hts⟩) q) (s - t₀) :=
      le_min dist_nonneg hd.le
    linarith [le_max_left (0 : ℝ) (-2 * (s - t₀))]

private lemma real_ray_step_id {t₁ s x : ℝ} (ht₁s : t₁ < s) :
    let d₁ := s - t₁
    let u := max 0 (x - t₁)
    max (-max u d₁) (-d₁ + -min |x - s| d₁) =
      max ((-max u d₁ + -max u d₁) + d₁) (-d₁ + -min |x - s| d₁) := by
  intro d₁ u
  have hd₁ : 0 < d₁ := sub_pos.mpr ht₁s
  rcases le_total u d₁ with hud | hdu
  · rw [max_eq_right hud]
    have hF : -d₁ + -min |x - s| d₁ ≤ -d₁ := by
      have : 0 ≤ min |x - s| d₁ := le_min (abs_nonneg _) hd₁.le
      linarith
    have hR : (-d₁ + -d₁) + d₁ = -d₁ := by ring
    rw [hR, max_eq_left hF]
  · rw [max_eq_left hdu]
    have hx_gt : t₁ < x := by
      by_contra hle
      have hu0 : u = 0 := max_eq_left (sub_nonpos.mpr (not_lt.mp hle))
      linarith
    have hu_eq : u = x - t₁ := max_eq_right (sub_nonneg.mpr hx_gt.le)
    have hsx : s ≤ x := by dsimp [d₁] at hdu; linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hsx)]
    rcases le_total (x - s) d₁ with hxsd | hdxs
    · rw [min_eq_left hxsd]
      have hF_eq : -d₁ + -(x - s) = -u := by rw [hu_eq]; dsimp [d₁]; ring
      rw [hF_eq, max_self, max_eq_right (by linarith)]
    · rw [min_eq_right hdxs]
      have hF_eq : -d₁ + -d₁ = -(2 * d₁) := by ring
      have hu2 : 2 * d₁ ≤ u := by rw [hu_eq]; dsimp [d₁] at hdxs ⊢; linarith
      rw [hF_eq, max_eq_right (by linarith), max_eq_right (by linarith)]

private lemma cfRayComplement_level_step_identity (Γ : TropicalCurve.{u})
    (r : Γ.Ray) {t₁ s : ℝ} (ht₁ : 0 < t₁) (ht₁s : t₁ < s) :
    let H₁ := (cfRayComplement Γ r t₁ ht₁)⁻¹
    let d₁ := s - t₁
    let F₁ := cfPoint Γ (Γ.graph.rayMap r s) d₁ (sub_pos.mpr ht₁s)
    (H₁ + algebraMap TropicalSemifield (Rat Γ) (ofReal d₁))⁻¹ +
        (ofReal (-d₁) : TropicalSemifield) • F₁ =
      (H₁ + algebraMap TropicalSemifield (Rat Γ) (ofReal d₁))⁻¹ ^ 2 *
          algebraMap TropicalSemifield (Rat Γ) (ofReal d₁) +
        (ofReal (-d₁) : TropicalSemifield) • F₁ := by
  intro H₁ d₁ F₁
  have hd₁ : 0 < d₁ := sub_pos.mpr ht₁s
  have hne_rc : cfRayComplement Γ r t₁ ht₁ ≠ 0 := cfRayComplement_ne_zero Γ r t₁ ht₁
  have hne_lhs : H₁ + algebraMap TropicalSemifield (Rat Γ) (ofReal d₁) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ ↦ f.eval (.finite (Γ.graph.rayMap r t₁))) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  apply Rat.ext_of_finite_eval
  intro q
  rw [Rat.eval_add_finite, Rat.eval_inv_finite _ _ hne_lhs, Rat.eval_add_finite,
    Rat.eval_inv_finite _ _ hne_rc, Rat.eval_algebraMap_ofReal, Rat.eval_smul_ofReal,
    eval_cfPoint_finite, Rat.eval_add_finite, Rat.eval_mul_finite,
    sq, Rat.eval_mul_finite, Rat.eval_inv_finite _ _ hne_lhs,
    Rat.eval_add_finite, Rat.eval_inv_finite _ _ hne_rc,
    Rat.eval_algebraMap_ofReal, Rat.eval_smul_ofReal,
    eval_cfPoint_finite]
  by_cases hq : q ∈ Γ.graph.openRaySet r
  · rcases hq with ⟨t, rfl⟩
    rw [← Γ.graph.rayMap_coe_Ioi r t, eval_cfRayComplement_rayMap_self Γ r t₁ ht₁ t.2.le,
      Γ.graph.dist_rayMap_eq_abs_sub r (ht₁.trans ht₁s).le t.2.le]
    simp only [neg_neg, ← EReal.coe_neg, ← EReal.coe_add, ereal_coe_max, EReal.coe_eq_coe_iff]
    exact real_ray_step_id (x := t.1) ht₁s
  · rw [eval_cfRayComplement_not_openRaySet Γ r t₁ ht₁ hq]
    simp only [neg_zero, ← EReal.coe_zero, ← EReal.coe_neg, ← EReal.coe_add, ereal_coe_max,
      EReal.coe_eq_coe_iff]
    have hle := Γ.graph.le_dist_ray_of_notMem_openRaySet r ⟨s, ht₁.trans ht₁s⟩ hq
    have hle' : d₁ ≤ dist (.ray r ⟨s, ht₁.trans ht₁s⟩) q :=
      by dsimp [d₁]; linarith [show (⟨s, ht₁.trans ht₁s⟩ : Set.Ioi (0 : ℝ)).1 = s from rfl]
    rw [Γ.graph.rayMap_of_pos r (ht₁.trans ht₁s)]
    have hmin_eq : min (dist (.ray r ⟨s, ht₁.trans ht₁s⟩) q) d₁ = min |t₁ - s| d₁ := by
      rw [min_eq_right hle', abs_of_nonpos (sub_nonpos.mpr ht₁s.le),
        min_eq_right (by dsimp [d₁]; linarith)]
    have h0_eq : (0 : ℝ) = max 0 (t₁ - t₁) := by simp
    rw [hmin_eq, h0_eq]
    exact real_ray_step_id (x := t₁) ht₁s

/-- Claim 3.14: For $r \in \Gamma_{1\infty}$, $t_0 > 0$ satisfying Claim 3.8,
and any $s > t_0$ ($z = \mathrm{rayMap}(r, s) \in (y, x)$ where
$y = \mathrm{rayMap}(r, t_0)$),
$\mathrm{Max}'_z \subset \{ x' \in \Gamma_2 \mid
\psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}(x') =
\mathrm{dist}(y, z) \}$. -/
theorem mem_maxPrimeFinite_ray_subset
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r : Γ₁.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hvalid : IsValidCfRayComplementLevel ψ r t₀ ht₀)
    {s : ℝ} (hts : t₀ < s) :
    maxPrimeFinite ψ (Γ₁.graph.rayMap r s) ⊆
      { x' : Γ₂.ExtPoint |
        (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' = ((s - t₀ : ℝ) : EReal) } := by
  intro z' hz'
  rw [Set.mem_ofPred_eq]
  have hd : 0 < s - t₀ := sub_pos.mpr hts
  have hid1 := congrArg ψ (cfRayComplement_inv_add_smul_cfPoint_eq Γ₁ r ht₀ hts)
  rw [map_add ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ, ← Algebra.smul_def] at hid1
  have hev1 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') hid1
  rw [Rat.eval_add, Rat.eval_smul_ofReal,
    (mem_maxPrimeFinite_iff_cfPoint ψ (Γ₁.graph.rayMap r s) (s - t₀) hd z').mpr hz',
    add_zero] at hev1
  have hge : ((s - t₀ : ℝ) : EReal) ≤ (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval z' := by
    rw [← hev1]; exact le_max_right _ _
  have hid2 := congrArg ψ (cfRayComplement_add_smul_cfPoint_eq Γ₁ r ht₀ hts)
  rw [map_add ψ, map_add ψ, AlgHom.commutes ψ, Algebra.smul_def, map_mul ψ,
    AlgHom.commutes ψ, ← Algebra.smul_def] at hid2
  have hev2 := congrArg (fun f : Rat Γ₂ ↦ f.eval z') hid2
  rw [Rat.eval_add, Rat.eval_add, Rat.eval_algebraMap_ofReal, Rat.eval_smul_ofReal,
    (mem_maxPrimeFinite_iff_cfPoint ψ (Γ₁.graph.rayMap r s) (s - t₀) hd z').mpr hz',
    add_zero] at hev2
  have hle : (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval z' ≤ ((s - t₀ : ℝ) : EReal) := by
    have hne : ψ (cfRayComplement Γ₁ r t₀ ht₀) ≠ 0 := fun h0 ↦
      cfRayComplement_ne_zero Γ₁ r t₀ ht₀ (hψ (h0.trans (map_zero ψ).symm))
    rw [map_inv₀ ψ, Rat.eval_inv _ _ hne]
    cases hv : (ψ (cfRayComplement Γ₁ r t₀ ht₀)).eval z' with
    | bot =>
      rw [hv, bot_sup_eq] at hev2
      have hbad : ((-2 * (s - t₀) : ℝ) : EReal) = ((-(s - t₀) : ℝ) : EReal) := by
        rw [← hev2, max_eq_right (EReal.coe_le_coe_iff.mpr (by linarith))]
      rw [EReal.coe_eq_coe_iff] at hbad; linarith
    | top =>
      have h0 := hvalid.1 z'
      rw [map_inv₀ ψ, Rat.eval_inv _ _ hne, hv] at h0
      cases h0
    | coe c =>
      rw [hv, ereal_coe_max, ereal_coe_max, EReal.coe_eq_coe_iff] at hev2
      rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
      have hnot_lt : ¬ (c < -(s - t₀)) := by
        intro hlt
        have hlt_max : max c (-2 * (s - t₀)) < -(s - t₀) := max_lt hlt (by linarith)
        rw [max_eq_right hlt_max.le] at hev2
        linarith
      linarith
  exact le_antisymm hle hge

/-- Claim 3.15: For $r \in \Gamma_{1\infty}$, $t_0 > 0$ satisfying Claim 3.8,
and any $s > t_0$ ($z = \mathrm{rayMap}(r, s) \in (y, x)$ where
$y = \mathrm{rayMap}(r, t_0)$),
$\{ x' \in \Gamma_2 \mid
\psi(\mathrm{CF}(\Gamma_1 \setminus (y, x], \infty))^{\odot(-1)}(x') =
\mathrm{dist}(y, z) \}
\subset \mathrm{Max}'_z$. -/
theorem ray_subset_maxPrimeFinite
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r : Γ₁.Ray) (t₀ : ℝ) (ht₀ : 0 < t₀)
    (hvalid : IsValidCfRayComplementLevel ψ r t₀ ht₀)
    {s : ℝ} (hts : t₀ < s) :
    { x' : Γ₂.ExtPoint |
      (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹).eval x' = ((s - t₀ : ℝ) : EReal) } ⊆
      maxPrimeFinite ψ (Γ₁.graph.rayMap r s) := by
  intro z' hz'
  rw [Set.mem_ofPred_eq] at hz'
  by_contra hnot
  have hloc : IsLocallyAffineNonzeroSlope (ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹) z' := by
    refine hvalid.2 z' ⟨?_, ?_⟩
    · rw [hz', ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith
    · rw [hz']; exact EReal.coe_lt_top _
  have hfin_z' : ∃ q' : Γ₂.graph.Point, z' = .finite q' := by
    rcases hloc with ⟨e, t_e, hq, _⟩ | ⟨r', t_r, hq, _⟩ <;> exact ⟨_, hq⟩
  rcases hfin_z' with ⟨q', rfl⟩
  let z := Γ₁.graph.rayMap r s
  have hlt0 : (ψ (cfPointInf Γ₁ z)).eval (.finite q') < 0 := by
    have hle : (ψ (cfPointInf Γ₁ z)).eval (.finite q') ≤ 0 := by
      have hsup : sSup (Set.range (ψ (cfPointInf Γ₁ z)).eval) = 0 := by
        rw [sSup_eval_eq ψ hψ, sSup_eval_cfPointInf]
      rw [← hsup]
      exact le_csSup (OrderTop.bddAbove _)
        (Set.mem_range_self (TropicalCurve.ExtPoint.finite q'))
    exact lt_of_le_of_ne hle hnot
  have hne_z : ψ (cfPointInf Γ₁ z) ≠ 0 := fun h0 ↦
    cfPointInf_ne_zero Γ₁ z (hψ (h0.trans (map_zero ψ).symm))
  have hz_coe : ∃ c_z : ℝ, c_z < 0 ∧
      (ψ (cfPointInf Γ₁ z)).eval (.finite q') = ((c_z : ℝ) : EReal) := by
    rcases hg : ψ (cfPointInf Γ₁ z) with ⟨_ | g'⟩
    · exact absurd hg hne_z
    · rw [hg] at hlt0
      change (⟨some g'⟩ : Rat Γ₂).eval (.finite q') < 0 at hlt0
      have hval : (⟨some g'⟩ : Rat Γ₂).eval (.finite q') = ((g'.toFun q' : ℝ) : EReal) := by
        rw [Rat.eval_some, NonzeroRat.eval_finite]
      rw [hval, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt0
      exact ⟨g'.toFun q', hlt0, hval⟩
  rcases hz_coe with ⟨c_z, hc_z_neg, hc_z_eq⟩
  let d₁ : ℝ := min ((s - t₀) / 2) (-c_z / 2)
  have hd₁ : 0 < d₁ := lt_min (half_pos (sub_pos.mpr hts)) (half_pos (by linarith))
  let t₁ : ℝ := s - d₁
  have ht₀t₁ : t₀ < t₁ := by
    have : d₁ ≤ (s - t₀) / 2 := min_le_left _ _
    dsimp [t₁]; linarith
  have ht₁ : 0 < t₁ := ht₀.trans ht₀t₁
  have ht₁s : t₁ < s := by dsimp [t₁]; linarith
  have hvalid₁ : IsValidCfRayComplementLevel ψ r t₁ ht₁ := hvalid.mono ht₁ ht₀t₁.le
  have hz'₁ : (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite q') = ((d₁ : ℝ) : EReal) := by
    have hrel := congrArg ψ (cfRayComplement_inv_relation Γ₁ r ht₀ ht₀t₁.le)
    rw [map_add ψ, map_one ψ, Algebra.smul_def, map_mul ψ, AlgHom.commutes ψ,
      ← Algebra.smul_def] at hrel
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite q')) hrel
    rw [Rat.eval_add, Rat.eval_smul_ofReal, Rat.eval_one, hz', ← EReal.coe_add,
      ← EReal.coe_zero, ereal_coe_max, max_eq_left (by dsimp [t₁]; linarith)] at he
    rw [show -(t₁ - t₀) + (s - t₀) = d₁ by dsimp [t₁]; ring] at he
    exact he.symm
  have hloc₁ : IsLocallyAffineNonzeroSlope (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹) (.finite q') := by
    refine hvalid₁.2 (.finite q') ⟨?_, ?_⟩
    · rw [hz'₁, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; exact hd₁
    · rw [hz'₁]; exact EReal.coe_lt_top _
  have hs_sub : s - t₁ = d₁ := by dsimp [t₁]; ring
  let U_open : Set Γ₂.graph.Point :=
    { w' : Γ₂.graph.Point |
        (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite w') < ((3 / 2 * d₁ : ℝ) : EReal) } ∩
      { w' : Γ₂.graph.Point |
        (ψ (cfPointInf Γ₁ z)).eval (.finite w') < ((-d₁ : ℝ) : EReal) }
  have hU_open : IsOpen U_open := by
    refine IsOpen.inter ?_ ?_
    · exact isOpen_Iio.preimage
        ((ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).continuous_eval.comp Γ₂.continuous_finitePoint)
    · exact isOpen_Iio.preimage
        ((ψ (cfPointInf Γ₁ z)).continuous_eval.comp Γ₂.continuous_finitePoint)
  have hq'_mem : q' ∈ U_open := by
    refine ⟨?_, ?_⟩
    · rw [Set.mem_ofPred_eq, hz'₁, EReal.coe_lt_coe_iff]; linarith
    · rw [Set.mem_ofPred_eq, hc_z_eq, EReal.coe_lt_coe_iff]
      have : d₁ ≤ -c_z / 2 := min_le_right _ _
      linarith
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hU_open q' hq'_mem
  obtain ⟨_, b, q₀, hq₀, _, hdb, _, hfb⟩ := hloc₁.exists_strict_lt_and_gt hη
  have hq₀_eq : q₀ = q' := TropicalCurve.ExtPoint.finite.inj hq₀.symm
  subst hq₀_eq
  have hb_mem : b ∈ U_open := hball (by rw [Metric.mem_ball, dist_comm]; exact hdb)
  have hfb_gt : ((d₁ : ℝ) : EReal) < (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite b) := by
    rwa [hz'₁] at hfb
  have hfb_lt : (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite b) < ((3 / 2 * d₁ : ℝ) : EReal) :=
    hb_mem.1
  have hF_b_eq : (ψ (cfPoint Γ₁ z d₁ hd₁)).eval (.finite b) = ((-d₁ : ℝ) : EReal) := by
    have hrel := congrArg ψ (cfPoint_eq_cfPointInf_add_ofReal Γ₁ z d₁ hd₁)
    rw [map_add ψ, AlgHom.commutes ψ] at hrel
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite b)) hrel
    rw [Rat.eval_add, Rat.eval_algebraMap_ofReal] at he
    rw [he, max_eq_right hb_mem.2.le]
  have hid := congrArg ψ (cfRayComplement_level_step_identity Γ₁ r ht₁ ht₁s)
  simp only [hs_sub, map_add, map_inv₀, map_mul, map_pow, AlgHom.commutes, map_smul] at hid
  have hev := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite b)) hid
  have hne_lhs : (ψ (cfRayComplement Γ₁ r t₁ ht₁))⁻¹ +
      algebraMap TropicalSemifield (Rat Γ₂) (ofReal d₁) ≠ 0 := by
    intro h0
    have he := congrArg (fun f : Rat Γ₂ ↦ f.eval (.finite b)) h0
    rw [Rat.eval_add_finite, Rat.eval_zero, Rat.eval_algebraMap_ofReal] at he
    rcases max_eq_bot.mp he with ⟨_, h2⟩; cases h2
  have hb_real : ∃ c : ℝ,
      (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite b) = ((c : ℝ) : EReal) := by
    cases hv : (ψ (cfRayComplement Γ₁ r t₁ ht₁)⁻¹).eval (.finite b) with
    | bot => rw [hv] at hfb_gt; exact absurd hfb_gt (not_lt_of_ge bot_le)
    | top => rw [hv] at hfb_lt; exact absurd hfb_lt (not_lt_of_ge le_top)
    | coe c => exact ⟨c, rfl⟩
  rcases hb_real with ⟨c, hc'⟩
  have hc : (ψ (cfRayComplement Γ₁ r t₁ ht₁))⁻¹.eval (.finite b) = ((c : ℝ) : EReal) := by
    rwa [map_inv₀ ψ] at hc'
  rw [hc', EReal.coe_lt_coe_iff] at hfb_gt hfb_lt
  rw [Rat.eval_add_finite, Rat.eval_inv_finite _ _ hne_lhs, Rat.eval_add_finite, hc,
    Rat.eval_algebraMap_ofReal, Rat.eval_smul_ofReal, hF_b_eq, Rat.eval_add_finite,
    Rat.eval_mul_finite, sq, Rat.eval_mul_finite, Rat.eval_inv_finite _ _ hne_lhs,
    Rat.eval_add_finite, hc, Rat.eval_algebraMap_ofReal,
    Rat.eval_smul_ofReal, hF_b_eq] at hev
  simp only [← EReal.coe_neg, ← EReal.coe_add, ereal_coe_max, EReal.coe_eq_coe_iff] at hev
  rw [max_eq_left hfb_gt.le, max_eq_left (by linarith)] at hev
  have hlt : max (-c + -c + d₁) (-d₁ + -d₁) < -c := max_lt (by linarith) (by linarith)
  linarith

end RayFibers

private noncomputable def rayTailExtSet (Γ : TropicalCurve.{u}) (r : Γ.Ray) (R : ℝ) :
    Set Γ.ExtPoint :=
  insert (.infty r) (TropicalCurve.ExtPoint.finite '' (Γ.graph.rayMap r '' Set.Ioi R))

private lemma isOpen_rayTailExtSet (Γ : TropicalCurve.{u}) (r : Γ.Ray) {R : ℝ} (hR : 0 ≤ R) :
    IsOpen (rayTailExtSet Γ r R) := by
  refine ⟨?_, fun r' hr' ↦ ?_⟩
  · have heq : {x : Γ.graph.Point | TropicalCurve.ExtPoint.finite x ∈ rayTailExtSet Γ r R} =
        Γ.graph.rayMap r '' Set.Ioi R := by
      ext x
      simp only [rayTailExtSet, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_image]
      constructor
      · rintro (h | ⟨y, hy, hxy⟩)
        · cases h
        · exact TropicalCurve.ExtPoint.finite.inj hxy ▸ hy
      · intro hx
        exact Or.inr ⟨x, hx, rfl⟩
    rw [heq]
    have hdiff : Γ.graph.rayMap r '' Set.Ioi R =
        Γ.graph.openRaySet r \ (Γ.graph.rayMap r '' Set.Icc 0 R) := by
      ext x
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_sdiff, mem_openRaySet_iff, Set.mem_Icc]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have ht0 : 0 < t := hR.trans_lt ht
        rw [Γ.graph.rayMap_of_pos r ht0]
        refine ⟨⟨⟨t, ht0⟩, rfl⟩, ?_⟩
        rintro ⟨s, ⟨hs0, hsR⟩, hst⟩
        have hinj := Γ.graph.injOn_rayMap_Ici r hs0 ht0.le
          (hst.trans (Γ.graph.rayMap_of_pos r ht0).symm)
        linarith
      · rintro ⟨⟨⟨t, ht0⟩, rfl⟩, hnot⟩
        refine ⟨t, ?_, Γ.graph.rayMap_coe_Ioi r ⟨t, ht0⟩⟩
        by_contra hle
        exact hnot ⟨t, ⟨ht0.le, not_lt.mp hle⟩, Γ.graph.rayMap_coe_Ioi r ⟨t, ht0⟩⟩
    rw [hdiff]
    exact (Γ.graph.isOpen_openRaySet r).sdiff
      (isCompact_Icc.image (Γ.graph.continuous_rayMap r)).isClosed
  · simp only [rayTailExtSet, Set.mem_insert_iff, Set.mem_image] at hr'
    rcases hr' with h | ⟨_, _, h⟩
    · have hr'_eq : r' = r := TropicalCurve.ExtPoint.infty.inj h
      rw [hr'_eq]
      exact ⟨R, hR, fun t ht ↦ Or.inr ⟨Γ.graph.rayMap r t, ⟨t, ht, rfl⟩, rfl⟩⟩
    · cases h

private instance firstCountableTopology_extPoint (Γ : TropicalCurve.{u}) :
    FirstCountableTopology Γ.ExtPoint where
  nhds_generated_countable x := by
    cases x with
    | finite q =>
      refine ⟨Set.range (fun n : ℕ ↦
          TropicalCurve.ExtPoint.finite '' Metric.ball q (1 / ((n : ℝ) + 1))),
        Set.countable_range _, le_antisymm ?_ ?_⟩
      · rw [Filter.le_generate_iff]
        rintro _ ⟨n, rfl⟩
        exact (Γ.isOpenMap_finitePoint _ Metric.isOpen_ball).mem_nhds
          ⟨q, Metric.mem_ball_self (by positivity), rfl⟩
      · intro U hU
        rw [Filter.mem_generate_iff]
        obtain ⟨V, hVU, hV_open, hqV⟩ := mem_nhds_iff.mp hU
        have hV_fin : IsOpen {p : Γ.graph.Point | TropicalCurve.ExtPoint.finite p ∈ V} := hV_open.1
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_fin q hqV
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / ε)
        have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have h1_lt : 1 / ((n : ℝ) + 1) < ε := by
          rw [div_lt_iff₀ hn_pos]
          have h1 := (div_lt_iff₀ hε).mp hn
          linarith
        refine ⟨{TropicalCurve.ExtPoint.finite '' Metric.ball q (1 / ((n : ℝ) + 1))},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, ?_⟩
        rw [Set.sInter_singleton]
        rintro _ ⟨p, hp, rfl⟩
        exact hVU (hball (Metric.ball_subset_ball h1_lt.le hp))
    | infty r =>
      refine ⟨Set.range (fun n : ℕ ↦ rayTailExtSet Γ r (n : ℝ)),
        Set.countable_range _, le_antisymm ?_ ?_⟩
      · rw [Filter.le_generate_iff]
        rintro _ ⟨n, rfl⟩
        exact (isOpen_rayTailExtSet Γ r (Nat.cast_nonneg n)).mem_nhds (Or.inl rfl)
      · intro U hU
        rw [Filter.mem_generate_iff]
        obtain ⟨V, hVU, hV_open, hrV⟩ := mem_nhds_iff.mp hU
        obtain ⟨R, _, htail⟩ := hV_open.2 r hrV
        obtain ⟨n, hn⟩ := exists_nat_gt R
        refine ⟨{rayTailExtSet Γ r (n : ℝ)},
          Set.singleton_subset_iff.mpr ⟨n, rfl⟩, Set.finite_singleton _, ?_⟩
        rw [Set.sInter_singleton]
        rintro z hz
        simp only [rayTailExtSet, Set.mem_insert_iff, Set.mem_image] at hz
        rcases hz with rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩
        · exact hVU hrV
        · exact hVU (htail t (hn.trans ht))

/-! ### 2. Global Fiber Coverage -/

section GlobalCoverage

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

/-- Claim 3.16: For any $x \in \Gamma_{1\infty}$,
$\mathrm{Max}'_x \subset \Gamma_{2\infty}$. -/
theorem maxPrimeInfty_subset_inftyPoints
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (r : Γ₁.Ray) :
    maxPrimeInfty ψ r ⊆ Γ₂.inftyPoints := by
  intro x' hx'
  rw [mem_maxPrimeInfty_iff_one] at hx'
  have hne : ψ (cfRayComplement Γ₁ r 1 zero_lt_one) ≠ 0 := fun h0 ↦
    cfRayComplement_ne_zero Γ₁ r 1 zero_lt_one (hψ (h0.trans (map_zero ψ).symm))
  rcases hg : ψ (cfRayComplement Γ₁ r 1 zero_lt_one) with ⟨_ | g'⟩
  · exact absurd hg hne
  · rw [map_inv₀ ψ, Rat.eval_inv _ _ hne, hg] at hx'
    change -((⟨some g'⟩ : Rat Γ₂).eval x') = ⊤ at hx'
    rw [Rat.eval_some] at hx'
    cases x' with
    | finite q' => rw [NonzeroRat.eval_finite] at hx'; cases hx'
    | infty r' => exact ⟨r', rfl⟩

private lemma isOpen_iUnion_maxPrimeFinite
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    IsOpen (⋃ p : Γ₁.graph.Point, maxPrimeFinite ψ p) := by
  rw [isOpen_iff_mem_nhds]
  intro x' hx'
  rcases Set.mem_iUnion.mp hx' with ⟨p, hp⟩
  obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ p
  have hvalidε : IsValidCfPointLevel ψ p ε hε :=
    ⟨fun z' ↦ (hvalid ε hε le_rfl).1 z', fun z' h ↦ (hvalid ε hε le_rfl).2 z' h⟩
  let W : Set Γ₂.ExtPoint :=
    { y' : Γ₂.ExtPoint | ((-ε : ℝ) : EReal) < (ψ (cfPoint Γ₁ p ε hε)).eval y' }
  have hW_open : IsOpen W := isOpen_Ioi.preimage (ψ (cfPoint Γ₁ p ε hε)).continuous_eval
  have hx'_W : x' ∈ W := by
    rw [Set.mem_ofPred_eq, (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε x').mpr hp,
      ← EReal.coe_zero, EReal.coe_lt_coe_iff]
    linarith
  refine Filter.mem_of_superset (hW_open.mem_nhds hx'_W) fun y' hy' ↦ ?_
  rw [Set.mem_ofPred_eq] at hy'
  have hle0 : (ψ (cfPoint Γ₁ p ε hε)).eval y' ≤ 0 := (hvalidε.1 y').2
  rcases eq_or_lt_of_le hle0 with heq0 | hlt0
  · exact Set.mem_iUnion.mpr ⟨p, (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε y').mp heq0⟩
  · have hy'_coe : ∃ d : ℝ, 0 < d ∧ d < ε ∧
        (ψ (cfPoint Γ₁ p ε hε)).eval y' = ((-d : ℝ) : EReal) := by
      have hne0 : ψ (cfPoint Γ₁ p ε hε) ≠ 0 := fun h0 ↦
        cfPoint_ne_zero Γ₁ p ε hε (hψ (h0.trans (map_zero ψ).symm))
      rcases hg : ψ (cfPoint Γ₁ p ε hε) with ⟨_ | g'⟩
      · exact absurd hg hne0
      · rw [hg] at hy' hlt0
        change ((-ε : ℝ) : EReal) < (⟨some g'⟩ : Rat Γ₂).eval y' at hy'
        change (⟨some g'⟩ : Rat Γ₂).eval y' < 0 at hlt0
        cases y' with
        | infty r' =>
          rw [Rat.eval_some, NonzeroRat.eval_infty] at hy' hlt0 ⊢
          split_ifs at hy' hlt0 with hpos hneg
          · exact absurd hlt0 (not_lt_of_ge le_top)
          · exact absurd hy' (not_lt_of_ge bot_le)
          · rw [EReal.coe_lt_coe_iff] at hy'
            rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt0
            refine ⟨-g'.rayTerminalIntercept r', by linarith, by linarith, ?_⟩
            rw [ite_eq_right hpos, ite_eq_right hneg, neg_neg]
        | finite q' =>
          rw [Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_lt_coe_iff] at hy'
          rw [Rat.eval_some, NonzeroRat.eval_finite, ← EReal.coe_zero,
            EReal.coe_lt_coe_iff] at hlt0
          refine ⟨-g'.toFun q', by linarith, by linarith, ?_⟩
          rw [Rat.eval_some, NonzeroRat.eval_finite, neg_neg]
    rcases hy'_coe with ⟨d, hd0, hdε, hd_eq⟩
    have hmem := sphere_subset_maxPrimeFinite_general ψ hψ p ε hε hvalidε hd0 hdε hd_eq
    simp only [Set.mem_iUnion] at hmem ⊢
    rcases hmem with ⟨y, _, hy_mem⟩
    exact ⟨y, hy_mem⟩

private lemma joined_segWalk (Γ : TropicalCurve.{u})
    {x y : Γ.graph.Point} (γ : Γ.graph.SegWalk x y) : Joined x y := by
  induction γ with
  | nil x => exact Joined.refl x
  | edgeSeg e s t hs ht rest ih =>
    have hpath : IsPathConnected (Set.Icc (0 : ℝ) (Γ.graph.edgeLen e)) :=
      (convex_Icc 0 (Γ.graph.edgeLen e)).isPathConnected
        ⟨0, Set.left_mem_Icc.mpr (Γ.graph.edgeLen_nonneg e)⟩
    have hpath' : IsPathConnected (Γ.graph.edgeMap e '' Set.Icc 0 (Γ.graph.edgeLen e)) :=
      hpath.image (Γ.graph.continuous_edgeMap e)
    have h1 : Joined (Γ.graph.edgeMap e s) (Γ.graph.edgeMap e t) :=
      (hpath'.joinedIn _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩).joined
    exact h1.trans ih
  | raySeg r s t hs ht rest ih =>
    have hpath : IsPathConnected (Set.Ici (0 : ℝ)) :=
      (convex_Ici (0 : ℝ)).isPathConnected ⟨0, Set.mem_Ici.mpr le_rfl⟩
    have hpath' : IsPathConnected (Γ.graph.rayMap r '' Set.Ici 0) :=
      hpath.image (Γ.graph.continuous_rayMap r)
    have h1 : Joined (Γ.graph.rayMap r s) (Γ.graph.rayMap r t) :=
      (hpath'.joinedIn _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩).joined
    exact h1.trans ih

/-- Claim 3.17:
$\bigcup_{x \in \Gamma_1 \setminus \Gamma_{1\infty}} \mathrm{Max}'_x \supset
\Gamma_2 \setminus \Gamma_{2\infty}$. -/
theorem finitePoints_subset_iUnion_maxPrimeFinite
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    Γ₂.finitePoints ⊆ ⋃ p : Γ₁.graph.Point, maxPrimeFinite ψ p := by
  let U : Set Γ₂.ExtPoint := ⋃ p : Γ₁.graph.Point, maxPrimeFinite ψ p
  have hU_open : IsOpen U := isOpen_iUnion_maxPrimeFinite ψ hψ
  let V_fin : Set Γ₂.graph.Point := { q' : Γ₂.graph.Point | (.finite q' : Γ₂.ExtPoint) ∈ U }
  have hV_open : IsOpen V_fin := hU_open.preimage Γ₂.continuous_finitePoint
  have hV_ne : V_fin.Nonempty := by
    obtain ⟨v₁⟩ := Γ₁.nonemptyV
    obtain ⟨x', hx'⟩ := nonempty_maxPrimeFinite ψ hψ (.vertex v₁)
    have hU_ne : U.Nonempty := ⟨x', Set.mem_iUnion.mpr ⟨.vertex v₁, hx'⟩⟩
    obtain ⟨y', hy'U, q', rfl⟩ := Γ₂.dense_finitePoints.inter_open_nonempty U hU_open hU_ne
    exact ⟨q', hy'U⟩
  have hV_closed : IsClosed V_fin := by
    rw [← isSeqClosed_iff_isClosed]
    intro q' q'_lim hq'_mem hq'_tendsto
    have hpick : ∀ n : ℕ, ∃ p : Γ₁.graph.Point,
        (.finite (q' n) : Γ₂.ExtPoint) ∈ maxPrimeFinite ψ p :=
      fun n ↦ Set.mem_iUnion.mp (hq'_mem n)
    choose p hp using hpick
    obtain ⟨x, φ, hφ_mono, hφ_tendsto⟩ :=
      CompactSpace.tendsto_subseq (fun n ↦ (.finite (p n) : Γ₁.ExtPoint))
    cases x with
    | finite p₀ =>
      have hp_lim : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) :=
        (Γ₁.isOpenEmbedding_finitePoint.isInducing.tendsto_nhds_iff (f := fun n ↦ p (φ n))).mpr
          hφ_tendsto
      obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ p₀
      have hvalidε : IsValidCfPointLevel ψ p₀ ε hε :=
        ⟨fun z' ↦ (hvalid ε hε le_rfl).1 z', fun z' h ↦ (hvalid ε hε le_rfl).2 z' h⟩
      have hdist_lim : Tendsto (fun n ↦ dist p₀ (p (φ n))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := p₀)).dist hp_lim
      have hev_eval : ∀ᶠ n in atTop,
          (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite (q' (φ n))) =
            ((-dist p₀ (p (φ n)) : ℝ) : EReal) := by
        filter_upwards [Metric.tendsto_nhds.mp hp_lim ε hε] with n hn
        rw [dist_comm] at hn
        by_cases heq : p₀ = p (φ n)
        · rw [← heq, dist_self, neg_zero, EReal.coe_zero,
            (mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε _).mpr (heq ▸ hp (φ n))]
        · have hd_pos : 0 < dist p₀ (p (φ n)) := dist_pos.mpr heq
          exact mem_maxPrimeFinite_sphere_subset ψ hψ p₀ ε hε hvalidε hd_pos hn
            (Set.mem_iUnion₂.mpr ⟨p (φ n), rfl, hp (φ n)⟩)
      have hlim1 : Tendsto (fun n ↦ (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite (q' (φ n)))) atTop
          (𝓝 ((ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite q'_lim))) :=
        (ψ (cfPoint Γ₁ p₀ ε hε)).continuous_eval.continuousAt.tendsto.comp
          (Γ₂.continuous_finitePoint.continuousAt.tendsto.comp
            (hq'_tendsto.comp hφ_mono.tendsto_atTop))
      have hlim2 : Tendsto (fun n ↦ ((-dist p₀ (p (φ n)) : ℝ) : EReal)) atTop (𝓝 0) :=
        (continuous_coe_real_ereal.tendsto 0).comp (by simpa using hdist_lim.neg)
      have heq0 : (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite q'_lim) = 0 :=
        tendsto_nhds_unique (hlim1.congr' hev_eval) hlim2
      exact Set.mem_iUnion.mpr ⟨p₀, (mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε _).mp heq0⟩
    | infty r₀ =>
      exfalso
      obtain ⟨t₀, ht₀, hvalid⟩ := exists_cfRayComplement_affine_level ψ hψ r₀
      have hvalid₀ : IsValidCfRayComplementLevel ψ r₀ t₀ ht₀ :=
        ⟨fun z' ↦ (hvalid t₀ ht₀ le_rfl).1 z', fun z' h ↦ (hvalid t₀ ht₀ le_rfl).2 z' h⟩
      let H := ψ (cfRayComplement Γ₁ r₀ t₀ ht₀)⁻¹
      have hH_cont : Tendsto (fun n ↦ H.eval (.finite (q' (φ n)))) atTop
          (𝓝 (H.eval (.finite q'_lim))) :=
        H.continuous_eval.continuousAt.tendsto.comp
          (Γ₂.continuous_finitePoint.continuousAt.tendsto.comp
            (hq'_tendsto.comp hφ_mono.tendsto_atTop))
      have hH_top : Tendsto (fun n ↦ H.eval (.finite (q' (φ n)))) atTop (𝓝 ⊤) := by
        rw [EReal.tendsto_nhds_top_iff_real]
        intro B
        let R := max t₀ (t₀ + B + 1)
        have hR : 0 ≤ R := ht₀.le.trans (le_max_left _ _)
        filter_upwards [hφ_tendsto ((isOpen_rayTailExtSet Γ₁ r₀ hR).mem_nhds (Or.inl rfl))]
          with n hn
        simp only [rayTailExtSet] at hn
        rcases hn with h | ⟨_, ⟨s, hs, hray_eq⟩, hfin_eq⟩
        · cases h
        · obtain hp_eq := TropicalCurve.ExtPoint.finite.inj hfin_eq
          rw [← hray_eq] at hp_eq
          rw [Set.mem_Ioi] at hs
          have hts : t₀ < s := (le_max_left _ _).trans_lt hs
          have hev := mem_maxPrimeFinite_ray_subset ψ hψ r₀ t₀ ht₀ hvalid₀ hts
            (hp_eq ▸ hp (φ n))
          rw [Set.mem_ofPred_eq] at hev
          dsimp [H]
          rw [hev, EReal.coe_lt_coe_iff]
          have : t₀ + B + 1 ≤ R := le_max_right _ _
          linarith
      have heq_top : H.eval (.finite q'_lim) = ⊤ := tendsto_nhds_unique hH_cont hH_top
      have hmem_inf : (.finite q'_lim : Γ₂.ExtPoint) ∈ maxPrimeInfty ψ r₀ :=
        (mem_maxPrimeInfty_iff ψ r₀ t₀ ht₀ (.finite q'_lim)).mp heq_top
      rcases maxPrimeInfty_subset_inftyPoints ψ hψ r₀ hmem_inf with ⟨r', hr'⟩
      cases hr'
  have hpre : PreconnectedSpace Γ₂.graph.Point :=
    let _ : PathConnectedSpace Γ₂.graph.Point :=
      ⟨Γ₂.instNonemptyPoint, fun x y ↦ joined_segWalk Γ₂ (exists_segWalk Fact.out x y).some⟩
    inferInstance
  have hV_univ : V_fin = Set.univ :=
    @IsClopen.eq_univ _ _ hpre _ ⟨hV_closed, hV_open⟩ hV_ne
  rintro _ ⟨q', rfl⟩
  have hmem : q' ∈ V_fin := hV_univ ▸ Set.mem_univ q'
  exact hmem

/-- Claim 3.18:
$\bigcup_{x \in \Gamma_1} \mathrm{Max}'_x = \Gamma_2$. -/
theorem iUnion_maxPrime_eq_univ
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    (⋃ x : Γ₁.ExtPoint, maxPrime ψ x) = Set.univ := by
  ext x'
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  by_cases hfin : ∃ p : Γ₁.graph.Point, x' ∈ maxPrimeFinite ψ p
  · rcases hfin with ⟨p, hp⟩
    exact ⟨.finite p, hp⟩
  · push Not at hfin
    have hnot_fin_pt : x' ∉ Γ₂.finitePoints := fun hx ↦ by
      rcases Set.mem_iUnion.mp (finitePoints_subset_iUnion_maxPrimeFinite ψ hψ hx) with ⟨p, hp⟩
      exact hfin p hp
    cases x' with
    | finite q' => exact absurd ⟨q', rfl⟩ hnot_fin_pt
    | infty r' =>
      let z' : ℕ → Γ₂.graph.Point := fun n ↦ Γ₂.graph.rayMap r' ((n : ℝ) + 1)
      have hz'_tendsto : Tendsto (fun n ↦ (.finite (z' n) : Γ₂.ExtPoint)) atTop
          (𝓝 (.infty r')) :=
        (Γ₂.tendsto_rayMap_inftyPoint r').comp
          (Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      have hpick : ∀ n : ℕ, ∃ p : Γ₁.graph.Point,
          (.finite (z' n) : Γ₂.ExtPoint) ∈ maxPrimeFinite ψ p :=
        fun n ↦ Set.mem_iUnion.mp
          (finitePoints_subset_iUnion_maxPrimeFinite ψ hψ ⟨z' n, rfl⟩)
      choose p hp using hpick
      obtain ⟨x, φ, hφ_mono, hφ_tendsto⟩ :=
        CompactSpace.tendsto_subseq (fun n ↦ (.finite (p n) : Γ₁.ExtPoint))
      cases x with
      | finite p₀ =>
        exfalso
        have hp_lim : Tendsto (fun n ↦ p (φ n)) atTop (𝓝 p₀) :=
          (Γ₁.isOpenEmbedding_finitePoint.isInducing.tendsto_nhds_iff (f := fun n ↦ p (φ n))).mpr
            hφ_tendsto
        obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ p₀
        have hvalidε : IsValidCfPointLevel ψ p₀ ε hε :=
          ⟨fun z' ↦ (hvalid ε hε le_rfl).1 z', fun z' h ↦ (hvalid ε hε le_rfl).2 z' h⟩
        have hdist_lim : Tendsto (fun n ↦ dist p₀ (p (φ n))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := p₀)).dist hp_lim
        have hev_eval : ∀ᶠ n in atTop,
            (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite (z' (φ n))) =
              ((-dist p₀ (p (φ n)) : ℝ) : EReal) := by
          filter_upwards [Metric.tendsto_nhds.mp hp_lim ε hε] with n hn
          rw [dist_comm] at hn
          by_cases heq : p₀ = p (φ n)
          · rw [← heq, dist_self, neg_zero, EReal.coe_zero,
              (mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε _).mpr (heq ▸ hp (φ n))]
          · have hd_pos : 0 < dist p₀ (p (φ n)) := dist_pos.mpr heq
            exact mem_maxPrimeFinite_sphere_subset ψ hψ p₀ ε hε hvalidε hd_pos hn
              (Set.mem_iUnion₂.mpr ⟨p (φ n), rfl, hp (φ n)⟩)
        have hlim1 : Tendsto (fun n ↦ (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.finite (z' (φ n)))) atTop
            (𝓝 ((ψ (cfPoint Γ₁ p₀ ε hε)).eval (.infty r'))) :=
          (ψ (cfPoint Γ₁ p₀ ε hε)).continuous_eval.continuousAt.tendsto.comp
            (hz'_tendsto.comp hφ_mono.tendsto_atTop)
        have hlim2 : Tendsto (fun n ↦ ((-dist p₀ (p (φ n)) : ℝ) : EReal)) atTop (𝓝 0) :=
          (continuous_coe_real_ereal.tendsto 0).comp (by simpa using hdist_lim.neg)
        have heq0 : (ψ (cfPoint Γ₁ p₀ ε hε)).eval (.infty r') = 0 :=
          tendsto_nhds_unique (hlim1.congr' hev_eval) hlim2
        exact hfin p₀ ((mem_maxPrimeFinite_iff_cfPoint ψ p₀ ε hε _).mp heq0)
      | infty r₀ =>
        refine ⟨.infty r₀, ?_⟩
        rw [maxPrime_infty]
        obtain ⟨t₀, ht₀, hvalid⟩ := exists_cfRayComplement_affine_level ψ hψ r₀
        have hvalid₀ : IsValidCfRayComplementLevel ψ r₀ t₀ ht₀ :=
          ⟨fun z' ↦ (hvalid t₀ ht₀ le_rfl).1 z', fun z' h ↦ (hvalid t₀ ht₀ le_rfl).2 z' h⟩
        let H := ψ (cfRayComplement Γ₁ r₀ t₀ ht₀)⁻¹
        have hH_cont : Tendsto (fun n ↦ H.eval (.finite (z' (φ n)))) atTop
            (𝓝 (H.eval (.infty r'))) :=
          H.continuous_eval.continuousAt.tendsto.comp (hz'_tendsto.comp hφ_mono.tendsto_atTop)
        have hH_top : Tendsto (fun n ↦ H.eval (.finite (z' (φ n)))) atTop (𝓝 ⊤) := by
          rw [EReal.tendsto_nhds_top_iff_real]
          intro B
          let R := max t₀ (t₀ + B + 1)
          have hR : 0 ≤ R := ht₀.le.trans (le_max_left _ _)
          filter_upwards [hφ_tendsto ((isOpen_rayTailExtSet Γ₁ r₀ hR).mem_nhds (Or.inl rfl))]
            with n hn
          simp only [rayTailExtSet] at hn
          rcases hn with h | ⟨_, ⟨s, hs, hray_eq⟩, hfin_eq⟩
          · cases h
          · obtain hp_eq := TropicalCurve.ExtPoint.finite.inj hfin_eq
            rw [← hray_eq] at hp_eq
            rw [Set.mem_Ioi] at hs
            have hts : t₀ < s := (le_max_left _ _).trans_lt hs
            have hev := mem_maxPrimeFinite_ray_subset ψ hψ r₀ t₀ ht₀ hvalid₀ hts
              (hp_eq ▸ hp (φ n))
            rw [Set.mem_ofPred_eq] at hev
            dsimp [H]
            rw [hev, EReal.coe_lt_coe_iff]
            have : t₀ + B + 1 ≤ R := le_max_right _ _
            linarith
        have heq_top : H.eval (.infty r') = ⊤ := tendsto_nhds_unique hH_cont hH_top
        exact (mem_maxPrimeInfty_iff ψ r₀ t₀ ht₀ (.infty r')).mp heq_top

end GlobalCoverage

/-! ### 3. Construction, Surjectivity, and Continuity of $\varphi : \Gamma_2 \to \Gamma_1$ -/

section ConstructedMap

variable {Γ₁ : TropicalCurve.{u}} {Γ₂ : TropicalCurve.{v}}

lemma existsUnique_mem_maxPrime
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x' : Γ₂.ExtPoint) :
    ∃! x : Γ₁.ExtPoint, x' ∈ maxPrime ψ x := by
  have huniv : x' ∈ ⋃ x : Γ₁.ExtPoint, maxPrime ψ x := by
    rw [iUnion_maxPrime_eq_univ ψ hψ]; exact Set.mem_univ x'
  rcases Set.mem_iUnion.mp huniv with ⟨x, hx⟩
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  by_contra hyx
  exact Set.disjoint_left.mp (pairwiseDisjoint_maxPrime ψ hyx) hy hx

/-- The induced map $\varphi : \Gamma_2 \to \Gamma_1$ sending $x' \in \mathrm{Max}'_x$
to $x$ (Section 3, Claims 3.9–3.11). -/
noncomputable def constructedFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    Γ₂.ExtPoint → Γ₁.ExtPoint :=
  fun x' ↦ (existsUnique_mem_maxPrime ψ hψ x').choose

lemma mem_maxPrime_constructedFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x' : Γ₂.ExtPoint) :
    x' ∈ maxPrime ψ (constructedFun ψ hψ x') :=
  (existsUnique_mem_maxPrime ψ hψ x').choose_spec.1

lemma constructedFun_eq_of_mem_maxPrime
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    {x : Γ₁.ExtPoint} {x' : Γ₂.ExtPoint} (hx' : x' ∈ maxPrime ψ x) :
    constructedFun ψ hψ x' = x :=
  ((existsUnique_mem_maxPrime ψ hψ x').choose_spec.2 x hx').symm

lemma constructedFun_eq_iff
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ)
    (x' : Γ₂.ExtPoint) (x : Γ₁.ExtPoint) :
    constructedFun ψ hψ x' = x ↔ x' ∈ maxPrime ψ x :=
  ⟨fun h ↦ h ▸ mem_maxPrime_constructedFun ψ hψ x',
   fun h ↦ constructedFun_eq_of_mem_maxPrime ψ hψ h⟩

/-- Surjectivity of $\varphi : \Gamma_2 \to \Gamma_1$ (Theorem 1.1 / Claim 3.19). -/
theorem surjective_constructedFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    Function.Surjective (constructedFun ψ hψ) := by
  intro x
  obtain ⟨x', hx'⟩ := nonempty_maxPrime ψ hψ x
  exact ⟨x', constructedFun_eq_of_mem_maxPrime ψ hψ hx'⟩

/-- Continuity of $\varphi : \Gamma_2 \to \Gamma_1$ (Section 3, Claims 3.12–3.15). -/
theorem continuous_constructedFun
    (ψ : Rat Γ₁ →ₐ[TropicalSemifield] Rat Γ₂) (hψ : Function.Injective ψ) :
    Continuous (constructedFun ψ hψ) := by
  rw [continuous_iff_seqContinuous]
  intro u x' hu
  let φ := constructedFun ψ hψ
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, ks, hks, hy⟩ := CompactSpace.tendsto_subseq (fun k ↦ φ (u (ns k)))
  have hsub_u : Tendsto (fun k ↦ u (ns (ks k))) atTop (𝓝 x') :=
    hu.comp (hns.comp hks.tendsto_atTop)
  suffices hy_eq : y = φ x' from
    ⟨ks, by dsimp [φ] at hy_eq; rw [← hy_eq]; exact hy⟩
  cases hx : φ x' with
  | finite p =>
    have hx'_mem : x' ∈ maxPrimeFinite ψ p := by
      have hm : x' ∈ maxPrime ψ (φ x') := mem_maxPrime_constructedFun ψ hψ x'
      rwa [hx, maxPrime_finite] at hm
    obtain ⟨ε, hε, hvalid⟩ := exists_cfPoint_affine_level ψ hψ p
    have hvalidε : IsValidCfPointLevel ψ p ε hε :=
      ⟨fun z' ↦ (hvalid ε hε le_rfl).1 z', fun z' h ↦ (hvalid ε hε le_rfl).2 z' h⟩
    let f := ψ (cfPoint Γ₁ p ε hε)
    have hf_lim : Tendsto (fun k ↦ f.eval (u (ns (ks k)))) atTop (𝓝 0) := by
      have h0 : f.eval x' = 0 := (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε x').mpr hx'_mem
      rw [← h0]
      exact f.continuous_eval.continuousAt.tendsto.comp hsub_u
    have hev_gt : ∀ᶠ k in atTop, ((-ε : ℝ) : EReal) < f.eval (u (ns (ks k))) :=
      hf_lim.eventually (isOpen_Ioi.mem_nhds (by
        rw [Set.mem_Ioi, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith))
    have hev_fin : ∀ᶠ k in atTop,
        ∃ q : Γ₁.graph.Point, φ (u (ns (ks k))) = .finite q ∧
          ((-dist p q : ℝ) : EReal) = f.eval (u (ns (ks k))) := by
      filter_upwards [hev_gt] with k hk
      have hle0 : f.eval (u (ns (ks k))) ≤ 0 := (hvalidε.1 _).2
      rcases eq_or_lt_of_le hle0 with heq0 | hlt0
      · have hm : u (ns (ks k)) ∈ maxPrimeFinite ψ p :=
          (mem_maxPrimeFinite_iff_cfPoint ψ p ε hε _).mp heq0
        refine ⟨p, constructedFun_eq_of_mem_maxPrime ψ hψ hm, ?_⟩
        rw [dist_self, neg_zero, EReal.coe_zero, heq0]
      · have hcoe : ∃ d : ℝ, 0 < d ∧ d < ε ∧
            f.eval (u (ns (ks k))) = ((-d : ℝ) : EReal) := by
          have hne0 : ψ (cfPoint Γ₁ p ε hε) ≠ 0 := fun h0 ↦
            cfPoint_ne_zero Γ₁ p ε hε (hψ (h0.trans (map_zero ψ).symm))
          rcases hg : ψ (cfPoint Γ₁ p ε hε) with ⟨_ | g'⟩
          · exact absurd hg hne0
          · cases hzk : u (ns (ks k)) with
            | infty r' =>
              dsimp [f] at hk hlt0
              rw [hzk, hg] at hk hlt0
              change ((-ε : ℝ) : EReal) < (⟨some g'⟩ : Rat Γ₂).eval (.infty r') at hk
              change (⟨some g'⟩ : Rat Γ₂).eval (.infty r') < 0 at hlt0
              rw [Rat.eval_some, NonzeroRat.eval_infty] at hk hlt0
              split_ifs at hk hlt0 with hpos hneg
              · exact absurd hlt0 (not_lt_of_ge le_top)
              · exact absurd hk (not_lt_of_ge bot_le)
              · rw [EReal.coe_lt_coe_iff] at hk
                rw [← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt0
                refine ⟨-g'.rayTerminalIntercept r', by linarith, by linarith, ?_⟩
                dsimp [f]; rw [hg]
                rw [Rat.eval_some, NonzeroRat.eval_infty, ite_eq_right hpos,
                  ite_eq_right hneg, neg_neg]
            | finite q' =>
              dsimp [f] at hk hlt0
              rw [hzk, hg] at hk hlt0
              change ((-ε : ℝ) : EReal) < (⟨some g'⟩ : Rat Γ₂).eval (.finite q') at hk
              change (⟨some g'⟩ : Rat Γ₂).eval (.finite q') < 0 at hlt0
              rw [Rat.eval_some, NonzeroRat.eval_finite, EReal.coe_lt_coe_iff] at hk
              rw [Rat.eval_some, NonzeroRat.eval_finite, ← EReal.coe_zero,
                EReal.coe_lt_coe_iff] at hlt0
              refine ⟨-g'.toFun q', by linarith, by linarith, ?_⟩
              dsimp [f]; rw [hg]
              rw [Rat.eval_some, NonzeroRat.eval_finite, neg_neg]
        rcases hcoe with ⟨d, hd0, hdε, hd_eq⟩
        have hmem := sphere_subset_maxPrimeFinite_general ψ hψ p ε hε hvalidε hd0 hdε hd_eq
        simp only [Set.mem_iUnion] at hmem
        rcases hmem with ⟨q, hpq, hq_mem⟩
        refine ⟨q, constructedFun_eq_of_mem_maxPrime ψ hψ hq_mem, ?_⟩
        rw [hpq, hd_eq]
    cases y with
    | infty r_bad =>
      exfalso
      let R := dist p (.vertex (Γ₁.graph.rayOrigin r_bad)) + ε + 2
      have hR : 0 ≤ R := by
        dsimp [R]
        linarith [dist_nonneg (x := p) (y := .vertex (Γ₁.graph.rayOrigin r_bad))]
      obtain ⟨k, hk_tail, ⟨q, hq_eq, hq_dist⟩, hq_gt⟩ :=
        ((hy.eventually ((isOpen_rayTailExtSet Γ₁ r_bad hR).mem_nhds (Or.inl rfl))).and
          (hev_fin.and hev_gt)).exists
      change φ (u (ns (ks k))) ∈
        insert (.infty r_bad)
          (TropicalCurve.ExtPoint.finite '' (Γ₁.graph.rayMap r_bad '' Set.Ioi R))
        at hk_tail
      rw [hq_eq, Set.mem_insert_iff, Set.mem_image] at hk_tail
      rcases hk_tail with h | ⟨_, ⟨s, hs, rfl⟩, hfin⟩
      · cases h
      · obtain rfl := TropicalCurve.ExtPoint.finite.inj hfin
        rw [Set.mem_Ioi] at hs
        rw [← hq_dist, EReal.coe_lt_coe_iff] at hq_gt
        have hdist : dist (.vertex (Γ₁.graph.rayOrigin r_bad)) (Γ₁.graph.rayMap r_bad s) = s := by
          rw [← Γ₁.graph.rayMap_zero r_bad,
            Γ₁.graph.dist_rayMap_eq_abs_sub r_bad le_rfl (hR.trans hs.le),
            sub_zero, abs_of_pos (hR.trans_lt hs)]
        have htri := dist_triangle (.vertex (Γ₁.graph.rayOrigin r_bad)) p (Γ₁.graph.rayMap r_bad s)
        dsimp [R] at hs
        rw [dist_comm p] at hs
        linarith
    | finite y₀ =>
      suffices hy₀p : y₀ = p by rw [hy₀p]
      refine dist_le_zero.mp (le_of_forall_pos_le_add fun η hη ↦ ?_)
      rw [zero_add]
      have hball_y₀ : ∀ᶠ k in atTop,
          φ (u (ns (ks k))) ∈ TropicalCurve.ExtPoint.finite '' Metric.ball y₀ (η / 2) :=
        hy.eventually ((Γ₁.isOpenMap_finitePoint _ Metric.isOpen_ball).mem_nhds
          ⟨y₀, Metric.mem_ball_self (half_pos hη), rfl⟩)
      have hval_small : ∀ᶠ k in atTop,
          ((- (η / 2) : ℝ) : EReal) < f.eval (u (ns (ks k))) :=
        hf_lim.eventually (isOpen_Ioi.mem_nhds (by
          rw [Set.mem_Ioi, ← EReal.coe_zero, EReal.coe_lt_coe_iff]; linarith [half_pos hη]))
      obtain ⟨k, ⟨q, hq_eq, hq_dist⟩, hq_ball, hq_gt⟩ :=
        (hev_fin.and (hball_y₀.and hval_small)).exists
      rw [hq_eq] at hq_ball
      rcases hq_ball with ⟨w, hw_ball, hw_eq⟩
      obtain rfl := TropicalCurve.ExtPoint.finite.inj hw_eq
      rw [Metric.mem_ball, dist_comm] at hw_ball
      rw [← hq_dist, EReal.coe_lt_coe_iff] at hq_gt
      have htri := dist_triangle y₀ w p
      rw [dist_comm w p] at htri
      linarith
  | infty r =>
    have hx'_mem : x' ∈ maxPrimeInfty ψ r := by
      have hm : x' ∈ maxPrime ψ (φ x') := mem_maxPrime_constructedFun ψ hψ x'
      rwa [hx, maxPrime_infty] at hm
    obtain ⟨t₀, ht₀, hvalid⟩ := exists_cfRayComplement_affine_level ψ hψ r
    have hvalid₀ : IsValidCfRayComplementLevel ψ r t₀ ht₀ :=
      ⟨fun z' ↦ (hvalid t₀ ht₀ le_rfl).1 z', fun z' h ↦ (hvalid t₀ ht₀ le_rfl).2 z' h⟩
    let H := ψ (cfRayComplement Γ₁ r t₀ ht₀)⁻¹
    have hH_lim : Tendsto (fun k ↦ H.eval (u (ns (ks k)))) atTop (𝓝 ⊤) := by
      have htop : H.eval x' = ⊤ := (mem_maxPrimeInfty_iff ψ r t₀ ht₀ x').mpr hx'_mem
      rw [← htop]
      exact H.continuous_eval.continuousAt.tendsto.comp hsub_u
    have hev_tail : ∀ R : ℝ, 0 ≤ R →
        ∀ᶠ k in atTop, φ (u (ns (ks k))) ∈ rayTailExtSet Γ₁ r R := by
      intro R hR
      let B : ℝ := max 0 (R - t₀) + 1
      have hB : 0 < B := by dsimp [B]; linarith [le_max_left (0 : ℝ) (R - t₀)]
      filter_upwards [hH_lim.eventually (isOpen_Ioi.mem_nhds
        (EReal.coe_lt_top B))] with k hk
      cases hv : H.eval (u (ns (ks k))) with
      | bot => rw [hv] at hk; cases hk
      | top =>
        have hm : u (ns (ks k)) ∈ maxPrimeInfty ψ r :=
          (mem_maxPrimeInfty_iff ψ r t₀ ht₀ _).mp hv
        have hφ_eq : φ (u (ns (ks k))) = .infty r :=
          constructedFun_eq_of_mem_maxPrime ψ hψ hm
        rw [hφ_eq]; exact Or.inl rfl
      | coe c =>
        rw [hv, EReal.coe_lt_coe_iff] at hk
        have hc_pos : 0 < c := by dsimp [B] at hk; linarith [le_max_left (0 : ℝ) (R - t₀)]
        let s := t₀ + c
        have hts : t₀ < s := by dsimp [s]; linarith
        have hs_sub : s - t₀ = c := by dsimp [s]; ring
        have hv' : H.eval (u (ns (ks k))) = ((s - t₀ : ℝ) : EReal) := by rw [hv, hs_sub]
        have hm := ray_subset_maxPrimeFinite ψ hψ r t₀ ht₀ hvalid₀ hts hv'
        have hφ_eq : φ (u (ns (ks k))) = .finite (Γ₁.graph.rayMap r s) :=
          constructedFun_eq_of_mem_maxPrime ψ hψ hm
        rw [hφ_eq]
        refine Or.inr ⟨Γ₁.graph.rayMap r s, ⟨s, ?_, rfl⟩, rfl⟩
        have hmax : R - t₀ ≤ max 0 (R - t₀) := le_max_right _ _
        dsimp [s, B] at hk ⊢
        exact lt_add_of_sub_left_lt (by linarith)
    cases y with
    | finite q₀ =>
      exfalso
      let R := dist q₀ (.vertex (Γ₁.graph.rayOrigin r)) + 2
      have hR : 0 ≤ R := by
        dsimp [R]; linarith [dist_nonneg (x := q₀) (y := .vertex (Γ₁.graph.rayOrigin r))]
      obtain ⟨k, hk_ball, hk_tail⟩ :=
        ((hy.eventually ((Γ₁.isOpenMap_finitePoint _ Metric.isOpen_ball).mem_nhds
          ⟨q₀, Metric.mem_ball_self zero_lt_one, rfl⟩)).and (hev_tail R hR)).exists
      simp only [Function.comp_apply] at hk_ball
      rcases hk_ball with ⟨w, hw_ball, hw_eq⟩
      rw [← hw_eq] at hk_tail
      simp only [rayTailExtSet, Set.mem_insert_iff, Set.mem_image] at hk_tail
      rcases hk_tail with h | ⟨_, ⟨s, hs, rfl⟩, hfin⟩
      · cases h
      · obtain rfl := TropicalCurve.ExtPoint.finite.inj hfin
        rw [Metric.mem_ball, dist_comm] at hw_ball
        rw [Set.mem_Ioi] at hs
        have hdist : dist (.vertex (Γ₁.graph.rayOrigin r)) (Γ₁.graph.rayMap r s) = s := by
          rw [← Γ₁.graph.rayMap_zero r,
            Γ₁.graph.dist_rayMap_eq_abs_sub r le_rfl (hR.trans hs.le),
            sub_zero, abs_of_pos (hR.trans_lt hs)]
        have htri := dist_triangle (.vertex (Γ₁.graph.rayOrigin r)) q₀ (Γ₁.graph.rayMap r s)
        dsimp [R] at hs
        rw [dist_comm q₀] at hs
        linarith
    | infty r₁ =>
      by_cases hr1 : r₁ = r
      · rw [hr1]
      · exfalso
        obtain ⟨k, hk1, hk2⟩ :=
          ((hy.eventually ((isOpen_rayTailExtSet Γ₁ r₁ le_rfl).mem_nhds (Or.inl rfl))).and
            (hev_tail 0 le_rfl)).exists
        simp only [Function.comp_apply, rayTailExtSet, Set.mem_insert_iff, Set.mem_image]
          at hk1 hk2
        set p_k := φ (u (ns (ks k)))
        rcases hk1 with h1 | ⟨_, ⟨s₁, hs₁, rfl⟩, h1⟩ <;>
          rcases hk2 with h2 | ⟨_, ⟨s₂, hs₂, rfl⟩, h2⟩
        · exact hr1 (TropicalCurve.ExtPoint.infty.inj (h1.symm.trans h2))
        · cases h2.trans h1
        · cases h1.trans h2
        · have hp_eq := TropicalCurve.ExtPoint.finite.inj (h1.trans h2.symm)
          rw [Γ₁.graph.rayMap_of_pos r₁ hs₁, Γ₁.graph.rayMap_of_pos r hs₂] at hp_eq
          cases hp_eq
          exact hr1 rfl

end ConstructedMap

end Papers.arxiv_2304_03508
