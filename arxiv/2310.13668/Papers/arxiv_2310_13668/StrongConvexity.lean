module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v1),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.GeometryDefs
public import Mathlib.Data.List.TFAE

import Papers.arxiv_2310_13668.GConvexity
import Papers.arxiv_2310_13668.GConvexityCharacterization
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Hadamard Distance Functions and Strong Convexity

Formalization of Sections 4.2–4.3 of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces* (`arXiv:2310.13668v1`):
$\mathrm{CAT}(0)$ geodesic distance convexity (`prp:geod:basics`, `lem:distFun`), strong
convexity characterizations (`prp:strongconv:chara`, with `prp_strongconv_chara_counterexample`),
and equivalence between $\mathcal{G}$-convexity and quadratic strong convexity
(`prp:gconvVSstrong`).

## Formalization Notes

- In `sec_distfun.tex` `\label{prp:geod:basics}` (iii), the source prints `- t(t-1)` where
  `- t(1-t)` is meant (used correctly in `\label{lem:distFun}`).
- In `sec_distfun.tex` `\label{prp:strongconv:chara}`, (iii) and (iv) are equivalent to (i) and
  (ii) when $\partial_D f(x) \ne \emptyset$ on $D$ (e.g. open $D$ and convex $f$ in $\mathbb{R}^k$);
  without this, $f(x) = -\|x\|^2$ on $\mathbb{R}$ satisfies (iii) and (iv) vacuously while failing
  strong convexity (`prp_strongconv_chara_counterexample`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

/-! ### Distance functions in Hadamard spaces (§4.2) -/

/-- The canonical $\mathrm{CAT}(0)$ geodesic `TauCeti.catZeroGeodesic q p` is a constant-speed
geodesic on $[0, 1]$ with speed $d(q, p)$ (`prp:geod:basics` (i)). -/
theorem isConstSpeedGeodesicOn_catZeroGeodesic {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (q p : Q) :
    IsConstSpeedGeodesicOn (TauCeti.catZeroGeodesic q p) (Icc 0 1) (dist q p) ∧
      TauCeti.catZeroGeodesic q p 0 = q ∧ TauCeti.catZeroGeodesic q p 1 = p := by
  rw [isConstSpeedGeodesicOn_iff]
  exact ⟨⟨convex_Icc 0 1, dist_nonneg, fun s hs t ht ↦ by
      rw [(TauCeti.isGeodesicSegment_catZeroGeodesic q p).dist_eq s hs t ht, mul_comm]⟩,
    TauCeti.catZeroGeodesic_zero q p, TauCeti.catZeroGeodesic_one q p⟩

/-- Uniqueness of constant-speed geodesics on $[0, 1]$ joining $q$ to $p$ in a $\mathrm{CAT}(0)$
metric space (`prp:geod:basics` (i)). -/
theorem eqOn_catZeroGeodesic_of_isConstSpeedGeodesicOn {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] {γ : ℝ → Q} {q p : Q} {L : ℝ}
    (hγ : IsConstSpeedGeodesicOn γ (Icc 0 1) L) (h0 : γ 0 = q) (h1 : γ 1 = p) :
    L = dist q p ∧ EqOn γ (TauCeti.catZeroGeodesic q p) (Icc 0 1) := by
  rw [isConstSpeedGeodesicOn_iff] at hγ
  have hL : L = dist q p := by
    have hd := hγ.2.2 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    rw [h0, h1, zero_sub, abs_neg, abs_one, mul_one] at hd; exact hd.symm
  subst hL; exact ⟨rfl, fun _ ht ↦ (⟨h0, h1, fun s hs t ht ↦ by
    rw [hγ.2.2 s hs t ht, mul_comm]⟩ : TauCeti.IsGeodesicSegment γ q p).eq_catZeroGeodesic ht⟩

/-- Continuity of $(q, p) \mapsto \gamma_{q, p}(t)$ for fixed $t \in [0, 1]$
(`prp:geod:basics` (ii)). -/
theorem continuous_catZeroGeodesic_pair {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (t : ℝ) :
    Continuous (fun pair : Q × Q ↦ TauCeti.catZeroGeodesic pair.1 pair.2 t) :=
  TauCeti.continuous_catZeroGeodesic.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))

/-- The $\mathrm{CAT}(0)$ quadratic segment inequality along `TauCeti.catZeroGeodesic`
(`prp:geod:basics` (iii)). -/
theorem dist_sq_catZeroGeodesic_le {Q : Type*} [MetricSpace Q]
    [TauCeti.IsCATZeroSpace Q] (y q p : Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist y (TauCeti.catZeroGeodesic q p t) ^ 2 ≤
      (1 - t) * dist y q ^ 2 + t * dist y p ^ 2 - t * (1 - t) * dist q p ^ 2 :=
  (TauCeti.isGeodesicSegment_catZeroGeodesic q p).dist_sq_le y ht

/-- Distance functions to a fixed point $y$ along any unit-speed geodesic in a $\mathrm{CAT}(0)$
metric space are $\mathcal{G}$-convex (`lem:distFun`). -/
theorem isGConvexOn_dist_geodesic {Q : Type*} [MetricSpace Q] [TauCeti.IsCATZeroSpace Q]
    {γ : ℝ → Q} {I : Set ℝ} (hγ : IsUnitSpeedGeodesicOn γ I) (y : Q) :
    IsGConvexOn (fun t ↦ dist y (γ t)) I := by
  rw [isUnitSpeedGeodesicOn_iff] at hγ
  by_cases hnt : I.Nontrivial
  · refine (isGConvexOn_of_secant_upper hγ.1 hnt fun t₁ ht₁ t₂ ht₂ ht₁₂ ↦ ?_).2.2.2
    have hpos12 : 0 < t₂ - t₁ := sub_pos.2 ht₁₂
    have habs : |t₁ - t₂| = t₂ - t₁ := by rw [abs_sub_comm, abs_of_pos hpos12]
    have hd12 : dist (γ t₁) (γ t₂) = t₂ - t₁ := by rw [hγ.2 t₁ ht₁ t₂ ht₂, habs]
    obtain ⟨g, hg, hg1, hg2⟩ := exists_isInClassG_eq_pair ht₁₂.ne
      (x₁ := dist y (γ t₁)) (x₂ := dist y (γ t₂)) dist_nonneg dist_nonneg
      (by rw [habs, ← hd12, dist_comm y (γ t₁), dist_comm y (γ t₂)]; exact abs_dist_sub_le _ _ _)
      (by rw [habs, ← hd12, dist_comm y (γ t₁)]; exact dist_triangle _ y _)
    refine ⟨g, hg, hg1, hg2, fun s hs ↦ ?_⟩
    let γt (u : ℝ) : Q := γ (t₁ + u * (t₂ - t₁)); set u := (s - t₁) / (t₂ - t₁)
    have hcmp := (⟨by simp [γt], by simp [γt], fun a ha b hb ↦ by
      rw [hγ.2 _ (hγ.1.ordConnected.out ht₁ ht₂ ⟨by nlinarith [ha.1], by nlinarith [ha.2]⟩) _
        (hγ.1.ordConnected.out ht₁ ht₂ ⟨by nlinarith [hb.1], by nlinarith [hb.2]⟩), hd12,
        show (t₁ + a * (t₂ - t₁)) - (t₁ + b * (t₂ - t₁)) = (a - b) * (t₂ - t₁) by ring,
        abs_mul, abs_of_pos hpos12]⟩ : TauCeti.IsGeodesicSegment γt (γ t₁) (γ t₂)).dist_sq_le y
      ⟨div_nonneg (sub_nonneg.2 hs.1) hpos12.le, (div_le_one hpos12).2 (sub_le_sub_right hs.2 _)⟩
    rw [show γt u = γ s by dsimp [γt, u]; rw [div_mul_cancel₀ _ hpos12.ne', add_sub_cancel],
      hd12] at hcmp
    rcases isInClassG_iff.1 hg with ⟨s₀, h, _, rfl⟩
    rw [show (1 - u) * dist y (γ t₁) ^ 2 + u * dist y (γ t₂) ^ 2 - u * (1 - u) * (t₂ - t₁) ^ 2 =
        inClassG s₀ h s ^ 2 by
      rw [inClassG_def, Real.sq_sqrt (by positivity), ← inClassG_sq_eq hg1, ← inClassG_sq_eq hg2]
      dsimp [u]; field_simp [hpos12.ne']; ring] at hcmp
    nlinarith [dist_nonneg (x := y) (y := γ s), inClassG_nonneg s₀ h s]
  · exact isGConvexOn_of_not_nontrivial (fun _ _ ↦ dist_nonneg) hnt

/-! ### Strong convexity and comparison with $\mathcal{G}$-convexity (§4.3) -/

/-- Unconditional equivalence `(i) ↔ (ii)` in `prp:strongconv:chara`: $f$ is $a$-strongly convex
on $D$ iff $x \mapsto f(x) - a\|x\|^2$ is convex on $D$. -/
theorem isStronglyConvexOn_iff_convexOn_sub_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} (ha : 0 < a) {f : E → ℝ} :
    IsStronglyConvexOn D a f ↔ ConvexOn ℝ D (fun x ↦ f x - a * ‖x‖ ^ 2) := by
  rw [isStronglyConvexOn_iff_strongConvexOn ha, strongConvexOn_iff_convex,
    show 2 * a / (2 : ℝ) = a by ring]

/-- Unconditional implication `(i) → (iii)` in `prp:strongconv:chara`. -/
theorem subgradient_ineq_of_isStronglyConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (hf : IsStronglyConvexOn D a f) :
    ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
      f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2 := by
  rcases isStronglyConvexOn_iff.1 hf with ⟨hD, _, hsc⟩
  intro x₀ hx₀ v hv x hx; rw [mem_subdifferential_iff] at hv
  have hlim : Tendsto (fun t : ℝ ↦ ⟪v, x - x₀⟫_ℝ + a * (1 - t) * ‖x - x₀‖ ^ 2) (𝓝[>] 0)
      (𝓝 (⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2)) := by
    simpa using ((show Continuous (fun t : ℝ ↦ ⟪v, x - x₀⟫_ℝ + a * (1 - t) * ‖x - x₀‖ ^ 2) by
      fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  linarith [le_of_tendsto hlim (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ by
    have hsub := hv (t • x + (1 - t) • x₀) (hD hx hx₀ ht.1.le (sub_nonneg.2 ht.2.le) (by ring))
    rw [show t • x + (1 - t) • x₀ - x₀ = t • (x - x₀) by module, real_inner_smul_right] at hsub
    exact le_of_mul_le_mul_left (show t * (⟪v, x - x₀⟫_ℝ + a * (1 - t) * ‖x - x₀‖ ^ 2) ≤
      t * (f x - f x₀) by linarith [hsc x hx x₀ hx₀ t ⟨ht.1.le, ht.2.le⟩]) ht.1)]

/-- Unconditional implication `(iii) → (iv)` in `prp:strongconv:chara`. -/
theorem subdifferential_monotone_of_subgradient_ineq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (h3 : ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
      f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2) :
    ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
      ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2 := by
  intro x hx z hz u hu v hv
  have hzx := h3 z hz v hv x hx; have hxz := h3 x hx u hu z hz
  rw [show z - x = -(x - z) by abel, inner_neg_right, norm_neg] at hxz
  rw [inner_sub_left]; linarith

/-- Unconditional implication `(i) → (iv)` in `prp:strongconv:chara`. -/
theorem subdifferential_monotone_of_isStronglyConvexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (hf : IsStronglyConvexOn D a f) :
    ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
      ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2 :=
  subdifferential_monotone_of_subgradient_ineq (subgradient_ineq_of_isStronglyConvexOn hf)

private lemma sum_range_cast_id (M : ℕ) :
    (∑ k ∈ Finset.range M, (k : ℝ)) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  induction M with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

private lemma subgradient_ineq_of_subdifferential_monotone {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (hD : Convex ℝ D) (hsub : ∀ x ∈ D, (subdifferential D f x).Nonempty)
    (h4 : ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
      ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2) :
    ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
      f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2 := by
  intro x₀ hx₀ v hv x hx; let d : E := x - x₀; let γ (s : ℝ) : E := x₀ + s • d
  have hbound_n (n : ℕ) (hn : 0 < n) :
      ⟪v, d⟫_ℝ + a * (1 - 1 / (n : ℝ)) * ‖d‖ ^ 2 ≤ f x - f x₀ := by
    have hn_pos : (0 : ℝ) < n := by positivity
    have hγm {k : ℕ} (hk : k ≤ n) : γ ((k : ℝ) / n) ∈ D := by
      rw [show γ ((k : ℝ) / n) = (1 - (k : ℝ) / n) • x₀ + ((k : ℝ) / n) • x by
        dsimp [γ, d]; module]
      exact hD hx₀ hx (sub_nonneg.2 (div_le_one_of_le₀ (by exact_mod_cast hk) hn_pos.le))
        (by positivity) (by ring)
    let pick : ℕ → E := fun
      | 0 => v
      | m + 1 => (hsub _ (hγm (Nat.min_le_right (m + 1) n))).choose
    have hpick {k : ℕ} (hk : k ≤ n) : pick k ∈ subdifferential D f (γ ((k : ℝ) / n)) := by
      cases k with
      | zero => simpa [pick, γ] using hv
      | succ m =>
        have h_eq : γ (((m + 1 : ℕ) : ℝ) / n) = γ ((min (m + 1) n : ℕ) / (n : ℝ)) := by
          rw [Nat.min_eq_left hk]
        rw [h_eq]; exact (hsub _ (hγm (Nat.min_le_right (m + 1) n))).choose_spec
    have hstep (k : ℕ) (hk : k < n) : (1 / (n : ℝ)) * ⟪v, d⟫_ℝ +
        (2 * a * ‖d‖ ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) ≤
          f (γ (((k + 1 : ℕ) : ℝ) / n)) - f (γ ((k : ℝ) / n)) := by
      have hk_sub := mem_subdifferential_iff.1 (hpick hk.le) _ (hγm hk)
      rw [show γ (((k + 1 : ℕ) : ℝ) / n) - γ ((k : ℝ) / n) = (1 / (n : ℝ)) • d by
        dsimp [γ]; rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; push_cast; ring,
        real_inner_smul_right] at hk_sub
      have hge : ⟪v, d⟫_ℝ + 2 * a * ((k : ℝ) / n) * ‖d‖ ^ 2 ≤ ⟪pick k, d⟫_ℝ := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos; · simp [pick]
        have hm := h4 (γ ((k : ℝ) / n)) (hγm hk.le) x₀ hx₀ _ (hpick hk.le) v hv
        rw [show γ ((k : ℝ) / n) - x₀ = ((k : ℝ) / n) • d by dsimp [γ]; abel,
          real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) / n), mul_pow, inner_sub_left,
          show 2 * a * (((k : ℝ) / n) ^ 2 * ‖d‖ ^ 2) =
            ((k : ℝ) / n) * (2 * a * ((k : ℝ) / n) * ‖d‖ ^ 2) by ring] at hm
        exact le_sub_iff_add_le'.1
          (le_of_mul_le_mul_left hm (div_pos (by exact_mod_cast hk_pos) hn_pos))
      exact (le_of_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left hge (by positivity : 0 ≤ 1 / (n : ℝ))).trans hk_sub)
    have h_sum := Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_range.1 hk)
    rw [Finset.sum_range_sub (fun k ↦ f (γ ((k : ℝ) / n))) n, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_cast_id]
      at h_sum
    simp only [γ, d, Nat.cast_zero, zero_div, zero_smul, add_zero, div_self hn_pos.ne', one_smul,
      add_sub_cancel] at h_sum
    refine le_trans (le_of_eq ?_) h_sum; field_simp [hn_pos.ne']; ring
  have hlim : Tendsto (fun n : ℕ ↦ ⟪v, d⟫_ℝ + a * (1 - 1 / (n : ℝ)) * ‖d‖ ^ 2) atTop
      (𝓝 (⟪v, d⟫_ℝ + a * ‖d‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat)).mul
      tendsto_const_nhds)
  linarith [le_of_tendsto hlim ((eventually_ge_atTop 1).mono hbound_n)]

private lemma isStronglyConvexOn_of_subgradient_ineq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (hD : Convex ℝ D) (ha : 0 < a) (hsub : ∀ x ∈ D, (subdifferential D f x).Nonempty)
    (h3 : ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
      f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2) : IsStronglyConvexOn D a f := by
  rw [isStronglyConvexOn_iff]; refine ⟨hD, ha, fun x hx y hy t ht ↦ ?_⟩
  set z := t • x + (1 - t) • y; have hz : z ∈ D := hD hx hy ht.1 (sub_nonneg.2 ht.2) (by ring)
  obtain ⟨v, hv⟩ := hsub z hz; have hzx := h3 z hz v hv x hx; have hzy := h3 z hz v hv y hy
  rw [show x - z = (1 - t) • (x - y) by dsimp [z]; module, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht.2)] at hzx
  rw [show y - z = -t • (x - y) by dsimp [z]; module, real_inner_smul_right, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at hzy
  linarith [add_le_add (mul_le_mul_of_nonneg_left hzx ht.1)
    (mul_le_mul_of_nonneg_left hzy (sub_nonneg.2 ht.2))]

/-- Full equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` in `prp:strongconv:chara` under nonemptiness
of the subdifferential $\partial_D f(x)$ at every $x \in D$. -/
theorem isStronglyConvexOn_tfae_of_subdifferential_nonempty {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {D : Set E} {a : ℝ} {f : E → ℝ}
    (hD : Convex ℝ D) (ha : 0 < a) (hsub : ∀ x ∈ D, (subdifferential D f x).Nonempty) :
    List.TFAE
      [IsStronglyConvexOn D a f, ConvexOn ℝ D (fun x ↦ f x - a * ‖x‖ ^ 2),
       ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
         f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2,
       ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
         ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2] := by
  tfae_have 1 ↔ 2 := isStronglyConvexOn_iff_convexOn_sub_norm_sq ha
  tfae_have 1 → 3 := subgradient_ineq_of_isStronglyConvexOn
  tfae_have 3 → 4 := subdifferential_monotone_of_subgradient_ineq
  tfae_have 4 → 3 := subgradient_ineq_of_subdifferential_monotone hD hsub
  tfae_have 3 → 1 := isStronglyConvexOn_of_subgradient_ineq hD ha hsub; tfae_finish

/-- Every continuous convex function on an open convex subset of a Hilbert space has a nonempty
subdifferential at each point of the domain. -/
theorem subdifferential_nonempty_of_isOpen_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {D : Set E} {f : E → ℝ}
    (hD_open : IsOpen D) (hf : ConvexOn ℝ D f) (hf_cont : ContinuousOn f D) :
    ∀ x₀ ∈ D, (subdifferential D f x₀).Nonempty := by
  intro x₀ hx₀; let A : Set (E × ℝ) := { p | p.1 ∈ D ∧ f p.1 < p.2 }
  have hA_open : IsOpen A := isOpen_iff_mem_nhds.2 fun p hp ↦
    ((continuous_fst.continuousAt.tendsto.eventually (hD_open.mem_nhds hp.1)).and
      ((continuous_snd.continuousAt.sub ((hf_cont.continuousAt
        (hD_open.mem_nhds hp.1)).comp continuous_fst.continuousAt)).eventually
        (Ioi_mem_nhds (sub_pos.2 hp.2)))).mono fun _ hq ↦ ⟨hq.1, sub_pos.1 hq.2⟩
  have hA_conv : Convex ℝ A := fun p hp q hq a b ha hb hab ↦ ⟨hf.1 hp.1 hq.1 ha hb hab, by
    have hfc := hf.2 hp.1 hq.1 ha hb hab; simp only [smul_eq_mul] at hfc
    rcases ha.eq_or_lt with rfl | ha_pos; · exact (by linarith : b = 1) ▸ by simpa using hq.2
    exact hfc.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp.2 ha_pos)
      (mul_le_mul_of_nonneg_left hq.2.le hb))⟩
  obtain ⟨L, hL⟩ := geometric_hahn_banach_open_point hA_conv hA_open
    (fun h : (x₀, f x₀) ∈ A ↦ (lt_irrefl (f x₀)) h.2)
  set c : ℝ := -L (0, 1)
  have hc : 0 < c := neg_pos.2 (by
    have hlt := hL (x₀, f x₀ + 1) ⟨hx₀, by dsimp; linarith⟩
    rw [show (x₀, f x₀ + 1) = (x₀, f x₀) + (0, 1) by ext <;> simp, L.map_add] at hlt; linarith)
  have hL_sp (x : E) (r : ℝ) : L (x, r) = L (x, 0) - c * r := by
    rw [show (x, r) = (x, 0) + r • (0, 1) by ext <;> simp, L.map_add, L.map_smul, smul_eq_mul]
    dsimp [c]; ring
  have hle_L : ∀ x ∈ D, c * (f x - f x₀) ≥ L (x - x₀, 0) := fun x hx ↦ by
    have hle := le_of_tendsto (by
      simpa using ((show Continuous (fun ε : ℝ ↦ L (x, 0) - c * (f x + ε)) by
        fun_prop).continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)) :
        Tendsto (fun ε : ℝ ↦ L (x, 0) - c * (f x + ε)) (𝓝[>] 0) (𝓝 (L (x, 0) - c * f x)))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ by
        have hlt := hL (x, f x + ε) ⟨hx, by dsimp; linarith [mem_Ioi.1 hε]⟩
        rw [hL_sp x (f x + ε), hL_sp x₀ (f x₀)] at hlt; exact hlt.le)
    rw [show (x - x₀, (0 : ℝ)) = (x, (0 : ℝ)) - (x₀, (0 : ℝ)) by ext <;> simp, L.map_sub]; linarith
  refine ⟨(InnerProductSpace.toDual ℝ E).symm ((1 / c) • (L.comp (ContinuousLinearMap.inl ℝ E ℝ))),
    mem_subdifferential_iff.2 fun x hx ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply]
  simp only [FunLike.coe_smul, ContinuousLinearMap.coe_comp,
    Pi.smul_apply, Function.comp_apply, ContinuousLinearMap.inl_apply, smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hle_L x hx) (by positivity : 0 ≤ 1 / c),
    show (1 / c) * (c * (f x - f x₀)) = f x - f x₀ by field_simp [hc.ne']]

/-- Every convex function on an open convex subset of a finite-dimensional real inner product
space has a nonempty subdifferential at each point of the domain. -/
theorem subdifferential_nonempty_of_isOpen {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {f : E → ℝ} (hD_open : IsOpen D) (hf : ConvexOn ℝ D f) :
    ∀ x₀ ∈ D, (subdifferential D f x₀).Nonempty :=
  subdifferential_nonempty_of_isOpen_of_continuousOn hD_open hf (hf.continuousOn hD_open)

/-- Full equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` in `prp:strongconv:chara` for continuous convex
functions on an open convex subset of a Hilbert space. -/
theorem isStronglyConvexOn_tfae_of_isOpen_of_continuousOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {D : Set E} {a : ℝ} {f : E → ℝ}
    (hD_open : IsOpen D) (ha : 0 < a) (hf : ConvexOn ℝ D f) (hf_cont : ContinuousOn f D) :
    List.TFAE
      [IsStronglyConvexOn D a f, ConvexOn ℝ D (fun x ↦ f x - a * ‖x‖ ^ 2),
       ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
         f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2,
       ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
         ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2] :=
  isStronglyConvexOn_tfae_of_subdifferential_nonempty hf.1 ha
    (subdifferential_nonempty_of_isOpen_of_continuousOn hD_open hf hf_cont)

/-- Full equivalence `(i) ↔ (ii) ↔ (iii) ↔ (iv)` in `prp:strongconv:chara` for convex functions on
an open convex subset of a finite-dimensional real inner product space (such as
`EuclideanSpace ℝ (Fin k)`). -/
theorem isStronglyConvexOn_tfae_of_isOpen_of_convexOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {D : Set E} {a : ℝ} {f : E → ℝ}
    (hD_open : IsOpen D) (ha : 0 < a) (hf : ConvexOn ℝ D f) :
    List.TFAE
      [IsStronglyConvexOn D a f, ConvexOn ℝ D (fun x ↦ f x - a * ‖x‖ ^ 2),
       ∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
         f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2,
       ∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
         ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2] :=
  isStronglyConvexOn_tfae_of_subdifferential_nonempty hf.1 ha
    (subdifferential_nonempty_of_isOpen hD_open hf)

/-- Counterexample showing that without nonemptiness of $\partial_D f(x)$, conditions (iii) and
(iv) of `prp:strongconv:chara` hold vacuously on $f(x) = -\|x\|^2$ over $\mathbb{R}^1$ while
strong convexity fails. -/
theorem prp_strongconv_chara_counterexample :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := univ
    let a : ℝ := 1
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ -‖x‖ ^ 2
    Convex ℝ D ∧ 0 < a ∧
      (∀ x₀ ∈ D, ∀ v ∈ subdifferential D f x₀, ∀ x ∈ D,
        f x ≥ f x₀ + ⟪v, x - x₀⟫_ℝ + a * ‖x - x₀‖ ^ 2) ∧
      (∀ x ∈ D, ∀ z ∈ D, ∀ u ∈ subdifferential D f x, ∀ v ∈ subdifferential D f z,
        ⟪u - v, x - z⟫_ℝ ≥ 2 * a * ‖x - z‖ ^ 2) ∧
      ¬ IsStronglyConvexOn D a f := by
  dsimp only; let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have he_norm : ‖e‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e]
  have he_ne : e ≠ 0 := by rw [← norm_ne_zero_iff, he_norm]; norm_num
  have hsub (x₀ : EuclideanSpace ℝ (Fin 1)) : subdifferential univ (fun x ↦ -‖x‖ ^ 2) x₀ = ∅ := by
    rw [eq_empty_iff_forall_notMem]; intro v hv; rw [mem_subdifferential_iff] at hv
    let w : EuclideanSpace ℝ (Fin 1) := if v = 0 then e else v
    have hw_pos : 0 < ‖w‖ ^ 2 :=
      sq_pos_of_ne_zero (norm_ne_zero_iff.2 (by by_cases h : v = 0 <;> simp [w, h, he_ne]))
    have hvw : 0 ≤ ⟪v, w⟫_ℝ := by by_cases h : v = 0 <;> simp [w, h]
    set t := (2 * |⟪x₀, w⟫_ℝ| + 1) / ‖w‖ ^ 2; have ht : 0 < t := div_pos (by positivity) hw_pos
    have h_ineq := hv (x₀ + t • w) (mem_univ _)
    simp only [add_sub_cancel_left, real_inner_smul_right, norm_add_sq_real, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht] at h_ineq
    have htw : t * ‖w‖ ^ 2 = 2 * |⟪x₀, w⟫_ℝ| + 1 := div_mul_cancel₀ _ hw_pos.ne'
    nlinarith [mul_pos ht (by linarith [neg_abs_le ⟪x₀, w⟫_ℝ] :
      0 < 2 * ⟪x₀, w⟫_ℝ + t * ‖w‖ ^ 2 + ⟪v, w⟫_ℝ)]
  refine ⟨convex_univ, zero_lt_one, fun x₀ _ v hv ↦ absurd hv (by simp [hsub x₀]),
    fun x _ z _ u hu ↦ absurd hu (by simp [hsub x]), fun hsc ↦ ?_⟩
  have hmid := (isStronglyConvexOn_iff.1 hsc).2.2 e (mem_univ e) (-e) (mem_univ (-e)) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  simp [show e - -e = (2 : ℝ) • e by module, norm_smul, he_norm] at hmid; norm_num at hmid

/-- If $f$ is $\mathcal{G}$-convex on a convex set $I \subseteq \mathbb{R}$, then $f^2$ is
strongly convex with modulus $1$ on $I$ (`prp:gconvVSstrong` (i)). -/
theorem isStronglyConvexOn_sq_of_isGConvexOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : IsGConvexOn f I) : IsStronglyConvexOn I 1 (fun t ↦ f t ^ 2) := by
  rw [isStronglyConvexOn_iff]; refine ⟨hI, zero_lt_one, fun x hx y hy t ht ↦ ?_⟩
  set z := t • x + (1 - t) • y
  obtain ⟨g, hg, hgz, hg_le⟩ := (isGConvexOn_iff.1 hf) z
    (hI hx hy ht.1 (sub_nonneg.2 ht.2) (by ring))
  rcases isInClassG_iff.1 hg with ⟨t₀, h, _, rfl⟩
  have hgx : inClassG t₀ h x ^ 2 ≤ f x ^ 2 := by nlinarith [inClassG_nonneg t₀ h x, hg_le x hx]
  have hgy : inClassG t₀ h y ^ 2 ≤ f y ^ 2 := by nlinarith [inClassG_nonneg t₀ h y, hg_le y hy]
  change f z ^ 2 ≤ _; rw [← hgz, show inClassG t₀ h z ^ 2 = t * inClassG t₀ h x ^ 2 +
    (1 - t) * inClassG t₀ h y ^ 2 - 1 * t * (1 - t) * ‖x - y‖ ^ 2 by
      simp only [inClassG_def, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)),
        Real.norm_eq_abs, sq_abs, z, smul_eq_mul]; ring]
  linarith [mul_le_mul_of_nonneg_left hgx ht.1, mul_le_mul_of_nonneg_left hgy (sub_nonneg.2 ht.2)]

private lemma convex_sub_sq_slope_bounds_of_isGConvex_cond {I : Set ℝ} {f : ℝ → ℝ}
    (hg_lip : LipschitzOnWith 1 (fun t ↦ Real.sqrt (f t)) I) (hf_nonneg : ∀ t ∈ I, 0 ≤ f t)
    {t₀ s : ℝ} (ht₀ : t₀ ∈ I) (hs : s ∈ I) (hne : s ≠ t₀) : let g := fun t ↦ Real.sqrt (f t)
    slope (fun u ↦ f u - u ^ 2) t₀ s ≤ 2 * g t₀ - 2 * min s t₀ ∧
      -2 * g t₀ - 2 * max s t₀ ≤ slope (fun u ↦ f u - u ^ 2) t₀ s := by
  intro g; have hpos : 0 < |s - t₀| := abs_pos.2 (sub_ne_zero.2 hne)
  have hl := hg_lip.dist_le_mul s hs t₀ ht₀; simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hl
  have hsl : |slope f t₀ s| ≤ 2 * g t₀ + |s - t₀| := by
    rw [slope_def_field, abs_div, div_le_iff₀ hpos, show f s - f t₀ = (g s - g t₀) * (g s + g t₀) by
        rw [← Real.sq_sqrt (hf_nonneg s hs), ← Real.sq_sqrt (hf_nonneg t₀ ht₀)]; ring,
      abs_mul, abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact (mul_le_mul hl (by linarith [(abs_le.1 hl).2]) (by positivity) hpos.le).trans_eq
      (mul_comm _ _)
  rw [show slope (fun u ↦ f u - u ^ 2) t₀ s = slope f t₀ s - (s + t₀) by
    rw [slope_def_field, slope_def_field]; field_simp [sub_ne_zero.2 hne]; ring]
  rcases lt_or_gt_of_ne hne with h | h
  · rw [min_eq_left h.le, max_eq_right h.le, abs_of_neg (sub_neg.2 h)] at *; exact
      ⟨by linarith [(abs_le.1 hsl).2], by linarith [(abs_le.1 hsl).1]⟩
  · rw [min_eq_right h.le, max_eq_left h.le, abs_of_pos (sub_pos.2 h)] at *; exact
      ⟨by linarith [(abs_le.1 hsl).2], by linarith [(abs_le.1 hsl).1]⟩

private lemma exists_inClassG_tangent_of_quad_lower {I : Set ℝ} {f : ℝ → ℝ}
    (hf_nonneg : ∀ t ∈ I, 0 ≤ f t) {t₀ c : ℝ} (ht₀ : t₀ ∈ I) (hc_abs : |c| ≤ 2 * Real.sqrt (f t₀))
    (hquad : ∀ s ∈ I, f s ≥ f t₀ + c * (s - t₀) + (s - t₀) ^ 2) :
    ∃ g', IsInClassG g' ∧ g' t₀ = Real.sqrt (f t₀) ∧ ∀ t ∈ I, g' t ≤ Real.sqrt (f t) := by
  rcases (Real.sqrt_nonneg (f t₀)).eq_or_lt with hg0 | hg_pos
  · obtain rfl : c = 0 := by rwa [← hg0, mul_zero, abs_nonpos_iff] at hc_abs
    refine ⟨inClassG t₀ 0, isInClassG_iff.2 ⟨t₀, 0, le_rfl, rfl⟩,
      by rw [inClassG_self le_rfl, ← hg0], fun s hs ↦ ?_⟩
    rw [inClassG_def, zero_pow two_ne_zero, add_zero]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sq_sqrt (hf_nonneg t₀ ht₀), hquad s hs])
  · set g₀ := Real.sqrt (f t₀); set v₀ := c / (2 * g₀)
    have hv_sq : v₀ ^ 2 ≤ 1 := by
      rw [← sq_abs v₀, abs_div, abs_of_pos (by positivity : 0 < 2 * g₀)]
      have : |c| / (2 * g₀) ≤ 1 := (div_le_one (by positivity)).2 hc_abs
      nlinarith [div_nonneg (abs_nonneg c) (by positivity : 0 ≤ 2 * g₀)]
    set s₀ := t₀ - g₀ * v₀; set h := Real.sqrt ((1 - v₀ ^ 2) * g₀ ^ 2)
    have hsq_h : h ^ 2 = (1 - v₀ ^ 2) * g₀ ^ 2 :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hv_sq) (sq_nonneg _))
    refine ⟨inClassG s₀ h, isInClassG_iff.2 ⟨s₀, h, Real.sqrt_nonneg _, rfl⟩, ?_, fun s hs ↦ ?_⟩
    · rw [inClassG_def, hsq_h, show (t₀ - s₀) ^ 2 + (1 - v₀ ^ 2) * g₀ ^ 2 = g₀ ^ 2 by
        dsimp [s₀]; ring, Real.sqrt_sq (Real.sqrt_nonneg _)]
    · rw [inClassG_def, hsq_h]; refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) (hquad s hs))
      conv_rhs => rw [← Real.sq_sqrt (hf_nonneg t₀ ht₀)]
      rw [show c = 2 * g₀ * v₀ from (mul_div_cancel₀ _ (by positivity : 2 * g₀ ≠ 0)).symm]
      dsimp [s₀, g₀]; ring

private lemma exists_inClassG_tangent_of_rightTrim {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hφ : ConvexOn ℝ I (fun u ↦ f u - u ^ 2)) (hf_nonneg : ∀ t ∈ I, 0 ≤ f t)
    (hg_lip : LipschitzOnWith 1 (fun t ↦ Real.sqrt (f t)) I) {t₀ : ℝ} (hrt : t₀ ∈ rightTrim I) :
    ∃ g', IsInClassG g' ∧ g' t₀ = Real.sqrt (f t₀) ∧ ∀ t ∈ I, g' t ≤ Real.sqrt (f t) := by
  let g (t : ℝ) := Real.sqrt (f t); let φ (u : ℝ) := f u - u ^ 2
  obtain ⟨ht₀, b, hbI, htb⟩ := mem_rightTrim_iff.1 hrt
  have hsub_oo : Ioo t₀ b ⊆ {y ∈ I | t₀ < y} :=
    fun u hu ↦ ⟨hI.ordConnected.out ht₀ hbI ⟨hu.1.le, hu.2.le⟩, hu.1⟩
  have hbd u (hu : u ∈ Ioo t₀ b) :=
    convex_sub_sq_slope_bounds_of_isGConvex_cond hg_lip hf_nonneg ht₀ (hsub_oo hu).1 hu.1.ne'
  have hbdd : BddBelow (slope φ t₀ '' Ioo t₀ b) := ⟨-2 * g t₀ - 2 * b, by
    rintro _ ⟨u, hu, rfl⟩; have hb := (hbd u hu).2; rw [max_eq_left hu.1.le] at hb; linarith [hu.2]⟩
  set d : ℝ := sInf (slope φ t₀ '' Ioo t₀ b)
  have htend : Tendsto (slope φ t₀) (𝓝[>] t₀) (𝓝 d) := ((hφ.monotoneOn_slope_gt ht₀).mono
    hsub_oo).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.2 htb) hbdd
  have hquad : ∀ s ∈ I, f s ≥ f t₀ + (d + 2 * t₀) * (s - t₀) + (s - t₀) ^ 2 := fun s hsI ↦ by
    have hφ_ineq : d * (s - t₀) ≤ φ s - φ t₀ := by
      rcases lt_trichotomy s t₀ with hst | rfl | hts
      · refine (div_le_iff_of_neg (sub_neg.2 hst)).1 ?_; rw [← slope_def_field]
        exact le_csInf ((nonempty_Ioo.2 htb).image _) fun _ ⟨u, hu, he⟩ ↦ he ▸
          hφ.slope_mono ht₀ ⟨hsI, hst.ne⟩ ⟨(hsub_oo hu).1, hu.1.ne'⟩ (hst.trans hu.1).le
      · simp
      · obtain ⟨u, htu, hub⟩ := exists_between (lt_min htb hts)
        refine (le_div_iff₀ (sub_pos.2 hts)).1 ?_; rw [← slope_def_field]
        exact (csInf_le hbdd (mem_image_of_mem _ ⟨htu, hub.trans_le (min_le_left _ _)⟩)).trans
          (hφ.slope_mono ht₀ ⟨(hsub_oo ⟨htu, hub.trans_le (min_le_left _ _)⟩).1, htu.ne'⟩
            ⟨hsI, hts.ne'⟩ (hub.le.trans (min_le_right _ _)))
    dsimp [φ] at hφ_ineq; linarith
  have hc_hi : d + 2 * t₀ ≤ 2 * g t₀ := by
    obtain ⟨u, hu⟩ := nonempty_Ioo.2 htb
    have h2 := (hbd u hu).1; rw [min_eq_right hu.1.le] at h2
    have h1 : d ≤ slope φ t₀ u := csInf_le hbdd (mem_image_of_mem _ hu); dsimp [φ] at h1; linarith
  have hc_lo : -(2 * g t₀) ≤ d + 2 * t₀ := by
    have ht0 : Tendsto (fun u : ℝ ↦ -2 * g t₀ - 2 * u) (𝓝[>] t₀) (𝓝 (-2 * g t₀ - 2 * t₀)) := by
      simpa using (show Continuous (fun u : ℝ ↦ -2 * g t₀ - 2 * u) by
        fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    linarith [le_of_tendsto_of_tendsto ht0 htend (Filter.Eventually.mono (Ioo_mem_nhdsGT htb)
      fun u hu ↦ by have hb := (hbd u hu).2; rwa [max_eq_left hu.1.le] at hb)]
  exact exists_inClassG_tangent_of_quad_lower hf_nonneg ht₀ (abs_le.2 ⟨hc_lo, hc_hi⟩) hquad

/-- If $f$ is nonnegative and strongly convex with modulus $1$ on a convex set $I \subseteq
\mathbb{R}$, and $\sqrt{f}$ is $1$-Lipschitz on $I$, then $\sqrt{f}$ is $\mathcal{G}$-convex
on $I$ (`prp:gconvVSstrong` (ii)). -/
theorem isGConvexOn_sqrt_of_isStronglyConvexOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : IsStronglyConvexOn I 1 f) (hf_nonneg : ∀ t ∈ I, 0 ≤ f t)
    (hg_lip : LipschitzOnWith 1 (fun t ↦ Real.sqrt (f t)) I) :
    IsGConvexOn (fun t ↦ Real.sqrt (f t)) I := by
  by_cases hnt : I.Nontrivial
  · rw [isGConvexOn_iff]; intro t₀ ht₀
    have hφ : ConvexOn ℝ I (fun u ↦ f u - u ^ 2) := by simpa [one_mul, Real.norm_eq_abs, sq_abs]
      using (isStronglyConvexOn_iff_convexOn_sub_norm_sq zero_lt_one).1 hf
    by_cases hrt : t₀ ∈ rightTrim I
    · exact exists_inClassG_tangent_of_rightTrim hI hφ hf_nonneg hg_lip hrt
    · obtain ⟨_, a, haI, hat⟩ := mem_leftTrim_iff.1 (mem_leftTrim_of_not_rightTrim hnt ht₀ hrt)
      let I' : Set ℝ := Neg.neg ⁻¹' I
      have hI' : Convex ℝ I' := fun x hx y hy a b ha hb hab ↦ by
        simpa only [I', mem_preimage, smul_eq_mul, neg_add, ← mul_neg] using hI hx hy ha hb hab
      obtain ⟨g', hg', hg'0, hg'_le⟩ := exists_inClassG_tangent_of_rightTrim hI'
        ⟨hI', fun x hx y hy a b ha hb hab ↦ by
          simpa [smul_eq_mul, neg_sq, show -(a * x + b * y) = a * -x + b * -y by ring,
            show (a * x + b * y) ^ 2 = (a * -x + b * -y) ^ 2 by ring] using hφ.2 hx hy ha hb hab⟩
        (fun t ht ↦ hf_nonneg (-t) ht) (LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by
          simpa only [NNReal.coe_one, one_mul, Real.dist_eq,
            show -x - -y = -(x - y) by ring, abs_neg] using hg_lip.dist_le_mul (-x) hx (-y) hy)
        (mem_rightTrim_iff.2 ⟨by simpa [I'] using ht₀, -a, by simpa [I'] using haI, neg_lt_neg hat⟩)
      rcases isInClassG_iff.1 hg' with ⟨s₀, h, hh, rfl⟩
      have hsym (t : ℝ) : inClassG (-s₀) h t = inClassG s₀ h (-t) := by
        rw [inClassG_def, inClassG_def]; congr 2; ring
      exact ⟨inClassG (-s₀) h, isInClassG_iff.2 ⟨-s₀, h, hh, rfl⟩,
        (hsym t₀).trans (by simpa only [neg_neg] using hg'0), fun t ht ↦ by
          rw [hsym]; simpa only [neg_neg] using hg'_le (-t) (by simpa [I'] using ht)⟩
  · exact isGConvexOn_of_not_nontrivial (fun _ _ ↦ Real.sqrt_nonneg _) hnt

end

end Papers.arxiv_2310_13668
