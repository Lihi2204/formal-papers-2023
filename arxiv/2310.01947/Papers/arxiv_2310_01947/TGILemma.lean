module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Henna Koivusalo, Jason Levesley, Benjamin Ward, Xintian Zhang, "The dimension of the set of
psi-badly approximable points in all ambient dimensions; on a question of Beresnevich and Velani",
arXiv:2310.01947 (v1), https://arxiv.org/abs/2310.01947. Original paper copyright (c) 2023 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2310_01947.LeadingRationals
public import Papers.arxiv_2310_01947.PruningMeasure

/-!
# The $T_{G,I}$ Lemma and Leading-Rational Enumeration (Remark 6)

Formalization of the first half of Section `\label{cD(B)}` (Section 5) of `arXiv:2310.01947v1`
(`compiler.tex`):

1. **Lemma 7 ($T_{G,I}$ Lemma)**: extraction of a finite pairwise disjoint family of balls
   $T_{G,I}$ with indices $\ge G$, contained in a surviving grid cube $I \in \mathcal{S}_{\ell(n)}$,
   capturing at least $\kappa_1 \lambda_d(I)$ ($\kappa_1 = C 5^{-d} 4^{-1}$) of its Lebesgue
   measure.
2. **Remark 6 (leading-rational enumeration, ball asymptotics, and nesting bridge)**:
   countability and infinitude of $Q(N, \tau)$, a canonical bijection
   `leadEnum : ℕ → (Fin d → ℤ) × ℕ` onto $Q(N, \tau)$, unboundedness of denominators, convergence
   of large and shrunken radii to $0$, eventual $4 r(B_i(\tau)) \le r(B_i)$ separation, the
   `limsup` density lower bound on every surviving cube, and the canonical nested surviving cube
   $I(i) \subseteq B_i(\tau)$ from Lemma 6.

## Main declarations

- `tgiConst`, `tgi_lemma_gridCube`, `tgi_lemma`: Lemma 7 ($T_{G,I}$ Lemma).
- `infinite_leadingRationals`, `exists_bijective_leadingRationals`, `leadEnum`,
  `leadCenter`, `leadBigRadius`, `leadTauRadius`, `leadBigBall`, `leadTauBall`,
  `volume_leadTauBall_toReal_eq`, `volume_leadBigBall_toReal_eq`, `tendsto_leadDen_atTop`,
  `tendsto_leadBigRadius_zero`, `tendsto_leadTauRadius_zero`,
  `eventually_four_mul_leadTauRadius_le`, `tendsto_leadTauRadius_rpow_neg_atTop`,
  `prunedCantorSet_subset_limsup_leadBigBall`, `limsup_leadBigBall_density`,
  `leadNestedStage`, `leadNestedCube`, `leadNestedCube_spec`: Remark 6 and Lemma 6 nesting.

## Source correspondence

`compiler.tex` (`arXiv:2310.01947v1`), Section `\label{cD(B)}`
(lines 855–934):
- Lemma 7 (`\label{TGI}`, lines 860–934): `tgiConst`, `tgi_lemma_gridCube`, `tgi_lemma`.
- Remark 6 (lines 876–888): `infinite_leadingRationals`, `exists_bijective_leadingRationals`,
  `leadEnum`, `tendsto_leadBigRadius_zero`, `prunedCantorSet_subset_limsup_leadBigBall`,
  `limsup_leadBigBall_density`.
- Nesting bridge for Subsection 5.1 Step 4(a) (lines 993–997): `leadNestedStage`,
  `leadNestedCube`, `leadNestedCube_spec`.

## Formalization notes

All delayed-pruning objects inherit the $N = M^d$ ($M \ge 2$) grid-subdivision parameterization
documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_01947

open Filter Finset MeasureTheory Metric Set
open scoped BigOperators ENNReal Topology

/-! ### 1. The $T_{G,I}$ Lemma -/

section TGILemma

/-- Packing density constant $\kappa_1 = C \cdot 5^{-d} \cdot 4^{-1}$ in the $T_{G,I}$ Lemma. -/
noncomputable def tgiConst (d : ℕ) (C : ℝ) : ℝ :=
  C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹

/-- Explicit formula for `tgiConst`. -/
theorem tgiConst_def (d : ℕ) (C : ℝ) :
    tgiConst d C = C * (5 : ℝ)⁻¹ ^ d * (4 : ℝ)⁻¹ := by
  rfl

/-- Positivity of `tgiConst` when `0 < C`. -/
theorem tgiConst_pos (d : ℕ) {C : ℝ} (hC : 0 < C) : 0 < tgiConst d C := by
  rw [tgiConst_def]
  positivity

/-- Single-cube $T_{G,I}$ packing lemma: for any grid cube `gridCube t M m idx` (`0 < t`, `0 < M`)
and any sequence of balls with radii tending to `0` whose `limsup` captures at least a `C > 0`
proportion of the cube's volume, for every threshold `G : ℕ` there exists a finite set `T` of
indices `i ≥ G` with positive radii whose balls are pairwise disjoint, lie inside
`gridOpenCube t M m idx`, and capture at least `tgiConst d C` of the cube's volume. -/
theorem tgi_lemma_gridCube {d t M m : ℕ} (ht : 0 < t) (hM : 0 < M)
    (idx : Fin d → Fin (gridCount d t M m))
    (c : ℕ → Fin d → ℝ) (r : ℕ → ℝ) (hr_tend : Tendsto r atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hmeas : ENNReal.ofReal C * volume (gridCube t M m idx) ≤
      volume (gridCube t M m idx ∩ limsup (fun i ↦ Metric.ball (c i) (r i)) atTop))
    (G : ℕ) :
    ∃ T : Finset ℕ, (∀ i ∈ T, G ≤ i ∧ 0 < r i) ∧
      (T : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) ∧
      (∀ i ∈ T, Metric.ball (c i) (r i) ⊆ gridOpenCube t M m idx) ∧
      ENNReal.ofReal (tgiConst d C) * volume (gridCube t M m idx) ≤
        volume (⋃ i ∈ T, Metric.ball (c i) (r i)) := by
  rw [gridCube_eq_closedBall] at hmeas ⊢
  rw [tgiConst_def]
  have hpack := vitali_ball_packing (gridCenter t M m idx) (half_pos (gridSide_pos ht hM m))
    c r hr_tend hC hmeas G
  simpa only [← gridOpenCube_eq_ball ht hM m idx] using hpack

/-- The $T_{G,I}$ Lemma on surviving cubes: under uniform `limsup` density `C > 0` on all
surviving cubes `idx ∈ survivingCubes d t M u τ n` (`n ≥ 1`), for every surviving cube and every
threshold `G : ℕ`, there exists a finite pairwise disjoint subfamily `T` of balls with indices
`i ≥ G` contained in `gridOpenCube t M (pruningLayer d u τ n) idx` (hence in `gridCube`) capturing
at least `tgiConst d C` of the cube's Lebesgue measure. -/
theorem tgi_lemma {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 0 < M)
    (c : ℕ → Fin d → ℝ) (r : ℕ → ℝ) (hr_tend : Tendsto r atTop (𝓝 0))
    {C : ℝ} (hC : 0 < C)
    (hmeas : ∀ n : ℕ, 1 ≤ n → ∀ idx ∈ survivingCubes d t M u τ n,
      ENNReal.ofReal C * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
        volume (gridCube t M (pruningLayer d u τ n) idx ∩
          limsup (fun i ↦ Metric.ball (c i) (r i)) atTop))
    {n : ℕ} (hn : 1 ≤ n) {idx : Fin d → Fin (gridCount d t M (pruningLayer d u τ n))}
    (hidx : idx ∈ survivingCubes d t M u τ n) (G : ℕ) :
    ∃ T : Finset ℕ, (∀ i ∈ T, G ≤ i ∧ 0 < r i) ∧
      (T : Set ℕ).PairwiseDisjoint (fun i ↦ Metric.ball (c i) (r i)) ∧
      (∀ i ∈ T, Metric.ball (c i) (r i) ⊆ gridOpenCube t M (pruningLayer d u τ n) idx) ∧
      ENNReal.ofReal (tgiConst d C) * volume (gridCube t M (pruningLayer d u τ n) idx) ≤
        volume (⋃ i ∈ T, Metric.ball (c i) (r i)) :=
  tgi_lemma_gridCube ht hM idx c r hr_tend hC (hmeas n hn idx hidx) G

end TGILemma

/-! ### 2. Leading-Rational Enumeration, Ball Radii, and Asymptotics -/

section LeadingEnumeration

private lemma exists_bijective_of_infinite_countable {α : Type*} [Countable α] {s : Set α}
    (hinf : s.Infinite) :
    ∃ e : ℕ → α, Function.Injective e ∧ Set.range e = s := by
  have : Infinite ↑s := hinf.to_subtype
  obtain ⟨hden⟩ := nonempty_denumerable ↑s
  let eqv : ℕ ≃ ↑s := (@Denumerable.eqv _ hden).symm
  refine ⟨fun n ↦ (eqv n).1, Subtype.val_injective.comp eqv.injective, ?_⟩
  ext x
  constructor
  · rintro ⟨n, rfl⟩; exact (eqv n).2
  · intro hx; exact ⟨eqv.symm ⟨x, hx⟩, by simp⟩

/-- Whenever the delayed-pruning Cantor set $\mathcal{C}^\tau(N)$ is nonempty, the set of leading
rationals $Q(N, \tau)$ is infinite. -/
theorem infinite_leadingRationals {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    (hne : (prunedCantorSet d t M u τ).Nonempty) :
    (leadingRationals d t M u τ).Infinite := by
  obtain ⟨x, hx⟩ := hne
  have hxW := prunedCantorSet_subset_wellApproxCubeOf_two hd ht ht_fac hM hu hτ hx
  refine (mem_wellApproxCubeOf_iff.1 hxW).2.mono ?_
  rintro ⟨p, q⟩ ⟨hpq, _⟩
  exact hpq

/-- Existence of an injective enumeration `e : ℕ → (Fin d → ℤ) × ℕ` with range
`leadingRationals d t M u τ` whenever `prunedCantorSet d t M u τ` is nonempty. -/
theorem exists_bijective_leadingRationals {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    (hne : (prunedCantorSet d t M u τ).Nonempty) :
    ∃ e : ℕ → (Fin d → ℤ) × ℕ,
      Function.Injective e ∧ Set.range e = leadingRationals d t M u τ :=
  exists_bijective_of_infinite_countable (infinite_leadingRationals hd ht ht_fac hM hu hτ hne)

/-- Canonical enumeration of `leadingRationals d t M u τ` (bijective onto `leadingRationals`
whenever the set is infinite, with dummy fallback `(0, 1)` otherwise). -/
noncomputable def leadEnum (d t M u : ℕ) (τ : ℝ) : ℕ → (Fin d → ℤ) × ℕ := by
  classical
  exact if h : (leadingRationals d t M u τ).Infinite then
    Classical.choose (exists_bijective_of_infinite_countable h)
  else
    fun _ ↦ (0, 1)

/-- Injectivity of `leadEnum d t M u τ` when `prunedCantorSet d t M u τ` is nonempty. -/
theorem leadEnum_injective {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    (hne : (prunedCantorSet d t M u τ).Nonempty) :
    Function.Injective (leadEnum d t M u τ) := by
  have hinf := infinite_leadingRationals hd ht ht_fac hM hu hτ hne
  simp only [leadEnum, hinf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bijective_of_infinite_countable hinf)).1

/-- The range of `leadEnum d t M u τ` equals `leadingRationals d t M u τ`. -/
theorem range_leadEnum {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    (hne : (prunedCantorSet d t M u τ).Nonempty) :
    Set.range (leadEnum d t M u τ) = leadingRationals d t M u τ := by
  have hinf := infinite_leadingRationals hd ht ht_fac hM hu hτ hne
  simp only [leadEnum, hinf, ↓reduceDIte]
  exact (Classical.choose_spec (exists_bijective_of_infinite_countable hinf)).2

/-- Every term of `leadEnum d t M u τ` lies in `leadingRationals d t M u τ`. -/
theorem leadEnum_mem {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    (hne : (prunedCantorSet d t M u τ).Nonempty) (i : ℕ) :
    leadEnum d t M u τ i ∈ leadingRationals d t M u τ := by
  rw [← range_leadEnum hd ht ht_fac hM hu hτ hne]
  exact Set.mem_range_self i

/-- Center $p_i / q_i \in \mathbb{R}^d$ of the $i$-th enumerated rational ball. -/
noncomputable def leadCenter {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) : Fin d → ℝ :=
  ratPoint (e i).1 (e i).2

/-- Explicit formula for `leadCenter`. -/
theorem leadCenter_def {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadCenter e i = ratPoint (e i).1 (e i).2 := by
  rfl

/-- Large ball radius $2 q_i^{-(1 + 1/d)}$ for the $i$-th enumerated rational. -/
noncomputable def leadBigRadius (d : ℕ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) : ℝ :=
  2 * ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹))

/-- Explicit formula for `leadBigRadius`. -/
theorem leadBigRadius_def (d : ℕ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadBigRadius d e i = 2 * ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := by
  rfl

/-- Positivity of `leadBigRadius` when the denominator is positive. -/
theorem leadBigRadius_pos {d : ℕ} {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ} (hq : 0 < (e i).2) :
    0 < leadBigRadius d e i := by
  rw [leadBigRadius_def]
  exact mul_pos zero_lt_two (Real.rpow_pos_of_pos (Nat.cast_pos.2 hq) _)

/-- Shrunken ball radius $q_i^{-(1 + \tau)}$ for the $i$-th enumerated rational. -/
noncomputable def leadTauRadius (τ : ℝ) {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) : ℝ :=
  ((e i).2 : ℝ) ^ (-(1 + τ))

/-- Explicit formula for `leadTauRadius`. -/
theorem leadTauRadius_def (τ : ℝ) {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadTauRadius τ e i = ((e i).2 : ℝ) ^ (-(1 + τ)) := by
  rfl

/-- Positivity of `leadTauRadius` when the denominator is positive. -/
theorem leadTauRadius_pos (τ : ℝ) {d : ℕ} {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ} (hq : 0 < (e i).2) :
    0 < leadTauRadius τ e i := by
  rw [leadTauRadius_def]
  exact Real.rpow_pos_of_pos (Nat.cast_pos.2 hq) _

/-- Upper bound `leadTauRadius τ e i ≤ 1` when `-1 ≤ τ` and `0 < (e i).2`. -/
theorem leadTauRadius_le_one {τ : ℝ} (hτ : -1 ≤ τ) {d : ℕ} {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ}
    (hq : 0 < (e i).2) :
    leadTauRadius τ e i ≤ 1 := by
  rw [leadTauRadius_def]
  exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.2 hq) (by linarith)

/-- Large open sup-norm ball $B_i = B(p_i / q_i, 2 q_i^{-(1 + 1/d)})$. -/
noncomputable def leadBigBall {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) : Set (Fin d → ℝ) :=
  Metric.ball (leadCenter e i) (leadBigRadius d e i)

/-- Explicit formula for `leadBigBall`. -/
theorem leadBigBall_def {d : ℕ} (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadBigBall e i = Metric.ball (leadCenter e i) (leadBigRadius d e i) := by
  rfl

/-- Shrunken open sup-norm ball $B_i(\tau) = B(p_i / q_i, q_i^{-(1 + \tau)})$. -/
noncomputable def leadTauBall {d : ℕ} (τ : ℝ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    Set (Fin d → ℝ) :=
  Metric.ball (leadCenter e i) (leadTauRadius τ e i)

/-- Explicit formula for `leadTauBall`. -/
theorem leadTauBall_def {d : ℕ} (τ : ℝ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadTauBall τ e i = Metric.ball (leadCenter e i) (leadTauRadius τ e i) := by
  rfl

/-- Exact real volume `(volume (leadTauBall τ e i)).toReal = (2 * leadTauRadius τ e i) ^ d`. -/
theorem volume_leadTauBall_toReal_eq {d : ℕ} (τ : ℝ) {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ}
    (hq : 0 < (e i).2) :
    (volume (leadTauBall τ e i)).toReal = (2 * leadTauRadius τ e i) ^ d := by
  rw [leadTauBall_def, volume_ball_pi _ (leadTauRadius_pos τ hq),
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two (leadTauRadius_pos τ hq).le) d)]

/-- Exact real volume of `leadBigBall e i` expressed in terms of `leadTauRadius τ e i`:
`(volume (leadBigBall e i)).toReal = 2 ^ (2 * d) * (leadTauRadius τ e i) ^ ((d + 1) / (1 + τ))`. -/
theorem volume_leadBigBall_toReal_eq {d : ℕ} {τ : ℝ} (hd : 1 ≤ d) (h1τ : 0 < 1 + τ)
    {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ} (hq : 0 < (e i).2) :
    (volume (leadBigBall e i)).toReal =
      (2 : ℝ) ^ (2 * d) * (leadTauRadius τ e i) ^ (((d : ℝ) + 1) / (1 + τ)) := by
  have hqR : (0 : ℝ) < ((e i).2 : ℝ) := Nat.cast_pos.2 hq
  have hdR : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  rw [leadBigBall_def, volume_ball_pi _ (leadBigRadius_pos hq),
    ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg zero_le_two (leadBigRadius_pos hq).le) d),
    leadBigRadius_def, leadTauRadius_def]
  rw [show 2 * (2 * ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹))) =
      ((2 : ℝ) ^ 2) * ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) by ring,
    mul_pow, ← pow_mul, ← Real.rpow_natCast (((e i).2 : ℝ) ^ _) d,
    ← Real.rpow_mul hqR.le, ← Real.rpow_mul hqR.le]
  congr 2
  field_simp [hdR.ne', h1τ.ne']

/-- Every injective enumeration of `leadingRationals d t M u τ` has denominators tending to
infinity. -/
theorem tendsto_leadDen_atTop {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 1 ≤ M)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_inj : Function.Injective e)
    (he_range : Set.range e = leadingRationals d t M u τ) :
    Tendsto (fun i ↦ (e i).2) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro K
  let S : Set ℕ := {i : ℕ | (e i).2 ≤ K}
  have hS_sub : S ⊆ e ⁻¹' {pq ∈ leadingRationals d t M u τ | pq.2 ≤ K} := fun i hi ↦
    ⟨he_range ▸ Set.mem_range_self i, hi⟩
  have hS_fin : S.Finite :=
    ((finite_leadingRationals_den_le ht hM K).preimage he_inj.injOn).subset hS_sub
  obtain ⟨N, hN⟩ := hS_fin.bddAbove
  refine ⟨N + 1, fun i hi ↦ ?_⟩
  by_contra hlt
  exact absurd (hN (show i ∈ S from (not_le.1 hlt).le)) (by omega)

/-- The large ball radii `leadBigRadius d e i` tend to `0`. -/
theorem tendsto_leadBigRadius_zero {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 1 ≤ M)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_inj : Function.Injective e)
    (he_range : Set.range e = leadingRationals d t M u τ) :
    Tendsto (leadBigRadius d e) atTop (𝓝 0) := by
  have hden : Tendsto (fun i ↦ ((e i).2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_leadDen_atTop ht hM he_inj he_range)
  have hpos : (0 : ℝ) < 1 + (d : ℝ)⁻¹ := by positivity
  have hlim := ((tendsto_rpow_neg_atTop hpos).comp hden).const_mul (2 : ℝ)
  rw [mul_zero] at hlim
  exact hlim

/-- The shrunken ball radii `leadTauRadius τ e i` tend to `0` when `-1 < τ`. -/
theorem tendsto_leadTauRadius_zero {d t M u : ℕ} {τ : ℝ} (ht : 0 < t) (hM : 1 ≤ M)
    (h1τ : 0 < 1 + τ) {e : ℕ → (Fin d → ℤ) × ℕ} (he_inj : Function.Injective e)
    (he_range : Set.range e = leadingRationals d t M u τ) :
    Tendsto (leadTauRadius τ e) atTop (𝓝 0) := by
  have hden : Tendsto (fun i ↦ ((e i).2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_leadDen_atTop ht hM he_inj he_range)
  exact (tendsto_rpow_neg_atTop h1τ).comp hden

/-- Eventually `4 * leadTauRadius τ e i ≤ leadBigRadius d e i` when `τ > 1 / d`. -/
theorem eventually_four_mul_leadTauRadius_le {d t M u : ℕ} {τ : ℝ}
    (ht : 0 < t) (hM : 1 ≤ M) (hτ : (d : ℝ)⁻¹ < τ)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_inj : Function.Injective e)
    (he_range : Set.range e = leadingRationals d t M u τ) :
    ∀ᶠ i in atTop, 4 * leadTauRadius τ e i ≤ leadBigRadius d e i := by
  have hden : Tendsto (fun i ↦ ((e i).2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_leadDen_atTop ht hM he_inj he_range)
  have hlim : Tendsto (fun i ↦ ((e i).2 : ℝ) ^ (-(τ - (d : ℝ)⁻¹))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (sub_pos.2 hτ)).comp hden
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with i hi
  have hq_pos : 0 < (e i).2 := pos_of_mem_leadingRationals hM (he_range ▸ Set.mem_range_self i)
  have hqR : (0 : ℝ) < ((e i).2 : ℝ) := Nat.cast_pos.2 hq_pos
  rw [leadTauRadius_def, leadBigRadius_def]
  have hsplit : ((e i).2 : ℝ) ^ (-(1 + τ)) =
      ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) * ((e i).2 : ℝ) ^ (-(τ - (d : ℝ)⁻¹)) := by
    rw [← Real.rpow_add hqR]; congr 1; ring
  rw [hsplit]
  have hrpos : 0 < ((e i).2 : ℝ) ^ (-(1 + (d : ℝ)⁻¹)) := Real.rpow_pos_of_pos hqR _
  nlinarith

/-- For any `ε > 0` and `0 < 1 + τ`, `(leadTauRadius τ e i) ^ (-ε) → ∞` as `i → ∞`. -/
theorem tendsto_leadTauRadius_rpow_neg_atTop {d t M u : ℕ} {τ ε : ℝ}
    (ht : 0 < t) (hM : 1 ≤ M) (h1τ : 0 < 1 + τ) (hε : 0 < ε)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_inj : Function.Injective e)
    (he_range : Set.range e = leadingRationals d t M u τ) :
    Tendsto (fun i ↦ (leadTauRadius τ e i) ^ (-ε)) atTop atTop := by
  have hden : Tendsto (fun i ↦ ((e i).2 : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_leadDen_atTop ht hM he_inj he_range)
  have heq : (fun i ↦ (leadTauRadius τ e i) ^ (-ε)) =
      fun i ↦ ((e i).2 : ℝ) ^ ((1 + τ) * ε) := by
    ext i
    rw [leadTauRadius_def, ← Real.rpow_mul (Nat.cast_nonneg _), neg_mul_neg]
  rw [heq]
  exact (tendsto_rpow_atTop (mul_pos h1τ hε)).comp hden

/-- Every point of `prunedCantorSet d t M u τ` belongs to `limsup (leadBigBall e) atTop` for any
enumeration `e` with `Set.range e = leadingRationals d t M u τ`. -/
theorem prunedCantorSet_subset_limsup_leadBigBall {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_range : Set.range e = leadingRationals d t M u τ) :
    prunedCantorSet d t M u τ ⊆ limsup (leadBigBall e) atTop := by
  intro x hxC
  have hxW := prunedCantorSet_subset_wellApproxCubeOf_two hd ht ht_fac hM hu hτ hxC
  rw [mem_wellApproxCubeOf_iff_ball (fun q hq ↦ mul_pos zero_lt_two (psiPower_pos _ hq))] at hxW
  set A : Set ((Fin d → ℤ) × ℕ) :=
    {pq ∈ leadingRationals d t M u τ |
      0 < pq.2 ∧ x ∈ Metric.ball (ratPoint pq.1 pq.2) (2 * psiPower ((d : ℝ)⁻¹) pq.2 / (pq.2 : ℝ))}
  have hpre_inf : (e ⁻¹' A).Infinite := by
    intro hfin
    have himg : e '' (e ⁻¹' A) = A :=
      Set.image_preimage_eq_of_subset (fun pq hpq ↦ he_range.symm ▸ hpq.1)
    exact hxW.2 (himg ▸ hfin.image e)
  rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop]
  intro N
  obtain ⟨i, hiA, hiN⟩ := hpre_inf.exists_gt N
  refine ⟨i, hiN.le, ?_⟩
  have hball : x ∈ Metric.ball (ratPoint (e i).1 (e i).2)
      (2 * psiPower ((d : ℝ)⁻¹) (e i).2 / ((e i).2 : ℝ)) := hiA.2.2
  rw [mul_div_assoc, psiPower_div_eq ((d : ℝ)⁻¹) hiA.2.1] at hball
  exact hball

/-- Any surviving-cube density lower bound for `prunedCantorSet d t M u τ` transfers to
`limsup (leadBigBall e) atTop`. -/
theorem limsup_leadBigBall_density {d t M u : ℕ} {τ C : ℝ}
    (hd : 1 ≤ d) (ht : 0 < t) (ht_fac : d.factorial < t ^ d)
    (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {e : ℕ → (Fin d → ℤ) × ℕ} (he_range : Set.range e = leadingRationals d t M u τ)
    {I : Set (Fin d → ℝ)}
    (hdens : ENNReal.ofReal C * volume I ≤ volume (I ∩ prunedCantorSet d t M u τ)) :
    ENNReal.ofReal C * volume I ≤ volume (I ∩ limsup (leadBigBall e) atTop) :=
  hdens.trans (measure_mono (Set.inter_subset_inter_right I
    (prunedCantorSet_subset_limsup_leadBigBall hd ht ht_fac hM hu hτ he_range)))

/-- Pruning stage $\lfloor \log_{M^d}(q_i) \rfloor$ associated with the $i$-th leading rational. -/
noncomputable def leadNestedStage (d M : ℕ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) : ℕ :=
  Nat.log (M ^ d) (e i).2

/-- Explicit formula for `leadNestedStage`. -/
theorem leadNestedStage_def (d M : ℕ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    leadNestedStage d M e i = Nat.log (M ^ d) (e i).2 := by
  rfl

/-- Canonical nested surviving grid cube $I(i) \subseteq B_i(\tau)$ selected by ball nesting
whenever $(e\,i)_2 \ge M^d$ (with fallback `∅` otherwise). -/
noncomputable def leadNestedCube (d t M u : ℕ) (τ : ℝ) (e : ℕ → (Fin d → ℤ) × ℕ) (i : ℕ) :
    Set (Fin d → ℝ) := by
  classical
  exact if h : ∃ idx ∈ survivingCubes d t M u τ (leadNestedStage d M e i),
      gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) idx ⊆ leadTauBall τ e i ∧
      volume (leadTauBall τ e i) ≤
        ENNReal.ofReal (nestingConst d t M u τ) *
          volume (gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) idx) then
    gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) (Classical.choose h)
  else
    ∅

/-- Specification of `leadNestedCube` when `e i ∈ leadingRationals d t M u τ` and
`M ^ d ≤ (e i).2`. -/
theorem leadNestedCube_spec {d t M u : ℕ} {τ : ℝ}
    (hd : 1 ≤ d) (ht2 : 2 ≤ t) (hM : 2 ≤ M) (hu : 3 < u) (hτ : (d : ℝ)⁻¹ < τ)
    {e : ℕ → (Fin d → ℤ) × ℕ} {i : ℕ}
    (he_mem : e i ∈ leadingRationals d t M u τ) (hq_ge : M ^ d ≤ (e i).2) :
    ∃ idx ∈ survivingCubes d t M u τ (leadNestedStage d M e i),
      leadNestedCube d t M u τ e i =
        gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) idx ∧
      leadNestedCube d t M u τ e i ⊆ leadTauBall τ e i ∧
      volume (leadTauBall τ e i) ≤
        ENNReal.ofReal (nestingConst d t M u τ) * volume (leadNestedCube d t M u τ e i) := by
  have hex : ∃ idx ∈ survivingCubes d t M u τ (leadNestedStage d M e i),
      gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) idx ⊆ leadTauBall τ e i ∧
      volume (leadTauBall τ e i) ≤
        ENNReal.ofReal (nestingConst d t M u τ) *
          volume (gridCube t M (pruningLayer d u τ (leadNestedStage d M e i)) idx) := by
    change ∃ idx ∈ survivingCubes d t M u τ (Nat.log (M ^ d) (e i).2),
      gridCube t M (pruningLayer d u τ (Nat.log (M ^ d) (e i).2)) idx ⊆ leadTauBall τ e i ∧
      volume (leadTauBall τ e i) ≤
        ENNReal.ofReal (nestingConst d t M u τ) *
          volume (gridCube t M (pruningLayer d u τ (Nat.log (M ^ d) (e i).2)) idx)
    simpa only [leadTauBall_def, leadCenter_def, leadTauRadius_def] using
      exists_survivingCube_subset_ball_of_ge hd ht2 hM hu hτ he_mem hq_ge
  simp only [leadNestedCube, hex, ↓reduceDIte]
  obtain ⟨hsurv, hsub, hvol⟩ := Classical.choose_spec hex
  exact ⟨Classical.choose hex, hsurv, rfl, hsub, hvol⟩

end LeadingEnumeration

end Papers.arxiv_2310_01947
