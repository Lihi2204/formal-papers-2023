module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cai fangzhou, "Feldman-Katok pseudo-orbits
   and topological pressure", arXiv:2305.04057, https://arxiv.org/abs/2305.04057. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04057.Common
public import Papers.arxiv_2305_04057.PseudoOrbits

/-!
# Scale Functions and Scaled Topological Pressure Definitions

Formalization of the definitions and spanning–separated equivalences of Section 2.3 of
Fangzhou Cai, *Feldman-Katok pseudo-orbits and topological pressure* (`arXiv:2305.04057`):
scale functions $S : (0, 1) \to (0, \infty)$, classical scaled pressure $Sdim(X, T, f, S)$,
periodic $\alpha$-pseudo-orbits $PPO_{n,\alpha}(X, T)$, pseudo-orbit scaled pressure
$PSdim(X, T, f, S)$, and periodic pseudo-orbit scaled pressure $PPSdim(X, T, f, S)$.

## Main declarations

- `Papers.arxiv_2305_04057.IsScaleFunction`: scale functions $S : (0, 1) \to (0, \infty)$ with
  $\lim_{x \to 0^+} S(\lambda x) / S(x) = 1$ for every $\lambda > 0$.
- `Papers.arxiv_2305_04057.scaledSpanSum`, `Papers.arxiv_2305_04057.scaledSepSum`,
  `Papers.arxiv_2305_04057.sdim`, `Papers.arxiv_2305_04057.sdim_eq_sep`: classical scaled
  partition sums and $Sdim(X, T, f, S)$.
- `Papers.arxiv_2305_04057.periodicPseudoOrbitSet`,
  `Papers.arxiv_2305_04057.IsSeqBowenSpanning`, `Papers.arxiv_2305_04057.IsSeqBowenSeparated`,
  `Papers.arxiv_2305_04057.poScaledSpanSum`, `Papers.arxiv_2305_04057.poScaledSepSum`,
  `Papers.arxiv_2305_04057.ppoScaledSpanSum`, `Papers.arxiv_2305_04057.ppoScaledSepSum`,
  `Papers.arxiv_2305_04057.psdim`, `Papers.arxiv_2305_04057.psdim_eq_sep`,
  `Papers.arxiv_2305_04057.ppsdim`, `Papers.arxiv_2305_04057.ppsdim_eq_sep`: periodic
  $\alpha$-pseudo-orbits and scaled pressures $PSdim$, $PPSdim$.

## Source correspondence

Corresponds to Section 2.3 (lines 465–498) of `main.tex`
(`arXiv:2305.04057`).

## Formalization Notes

None.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Finset Function Set Topology
open scoped Topology NNReal

namespace Papers.arxiv_2305_04057

section ERealAndGrowthHelpers

private lemma ereal_div_coe_eq_mul_inv (a : EReal) {c : ℝ} (_hc : c ≠ 0) :
    a / (c : EReal) = a * ((c⁻¹ : ℝ) : EReal) := by
  rw [div_eq_mul_inv, ← EReal.coe_inv]

/-- Monotonicity of division by a positive real scalar in `EReal`. -/
lemma ereal_div_coe_le_div_coe {a b : EReal} (hab : a ≤ b) {c : ℝ} (hc : 0 < c) :
    a / (c : EReal) ≤ b / (c : EReal) := by
  rw [ereal_div_coe_eq_mul_inv a hc.ne', ereal_div_coe_eq_mul_inv b hc.ne']
  exact mul_le_mul_of_nonneg_right hab (EReal.coe_nonneg.mpr (inv_pos.mpr hc).le)

private lemma ereal_div_coe_mul_scale {a : EReal} {s₁ s₂ : ℝ} (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) :
    a / (s₂ : EReal) = ((s₁ / s₂ : ℝ) : EReal) * (a / (s₁ : EReal)) := by
  rw [ereal_div_coe_eq_mul_inv a hs₂, ereal_div_coe_eq_mul_inv a hs₁, div_eq_mul_inv,
    EReal.coe_mul, mul_left_comm]
  congr 1; norm_cast; field_simp [hs₁, hs₂]

private lemma ereal_add_mul_coe_of_pos (a b : EReal) {c : ℝ} (hc : 0 < c) :
    (a + b) * (c : EReal) = a * (c : EReal) + b * (c : EReal) := by
  have hc_pos : (0 : EReal) < (c : EReal) := EReal.coe_pos.mpr hc
  induction a with
  | bot => rw [EReal.bot_add, EReal.bot_mul_of_pos hc_pos, EReal.bot_add]
  | top => induction b with
    | bot => rw [EReal.add_bot, EReal.bot_mul_of_pos hc_pos, EReal.add_bot]
    | top => rw [EReal.top_add_top, EReal.top_mul_of_pos hc_pos, EReal.top_add_top]
    | coe y =>
      rw [EReal.top_add_coe, EReal.top_mul_of_pos hc_pos, ← EReal.coe_mul, EReal.top_add_coe]
  | coe x => induction b with
    | bot => rw [EReal.add_bot, EReal.bot_mul_of_pos hc_pos, EReal.add_bot]
    | top => rw [EReal.coe_add_top, EReal.top_mul_of_pos hc_pos, ← EReal.coe_mul, EReal.coe_add_top]
    | coe y => simp only [← EReal.coe_add, ← EReal.coe_mul, add_mul]

/-- Positive scalar multiplication maps `𝓝[>] 0` into `𝓝[>] 0`. -/
lemma tendsto_nhdsGT_mul_const {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε ↦ mul_pos hc hε⟩
  have hcont : ContinuousAt (fun ε : ℝ ↦ c * ε) 0 :=
    (continuous_const.mul continuous_id).continuousAt
  simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds

private lemma limsup_coe_mul_add_coe_le {g : ℝ → EReal} {r c e : ℝ → ℝ}
    (hr : Tendsto r (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)))
    (hc : Tendsto c (𝓝[>] (0 : ℝ)) (𝓝 1)) (he : Tendsto e (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    limsup (fun ε : ℝ ↦ (c ε : EReal) * g (r ε) + (e ε : EReal)) (𝓝[>] (0 : ℝ)) ≤
      limsup g (𝓝[>] (0 : ℝ)) := by
  by_contra hnot; push Not at hnot
  obtain ⟨β, hβ_gt, hβ_lt⟩ := EReal.exists_between_coe_real hnot
  obtain ⟨γ, hγ_gt, hγ_lt⟩ := EReal.exists_between_coe_real hβ_gt
  have hg_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), g (r ε) ≤ (γ : EReal) :=
    (hr.eventually (eventually_lt_of_limsup_lt hγ_gt)).mono fun _ h ↦ h.le
  have hce_lim : Tendsto (fun ε : ℝ ↦ c ε * γ + e ε) (𝓝[>] (0 : ℝ)) (𝓝 γ) := by
    simpa using (hc.mul_const γ).add he
  have hce_ev : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < c ε ∧ c ε * γ + e ε < β :=
    (hc.eventually (Ioi_mem_nhds zero_lt_one)).and
      (hce_lim.eventually (gt_mem_nhds (EReal.coe_lt_coe_iff.mp hγ_lt)))
  have hle : limsup (fun ε : ℝ ↦ (c ε : EReal) * g (r ε) + (e ε : EReal)) (𝓝[>] (0 : ℝ)) ≤
      (β : EReal) := by
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hg_ev, hce_ev] with ε hg ⟨hc_pos, hce_lt⟩
    calc (c ε : EReal) * g (r ε) + (e ε : EReal)
        ≤ (c ε : EReal) * (γ : EReal) + (e ε : EReal) := by gcongr
      _ = ((c ε * γ + e ε : ℝ) : EReal) := by rw [← EReal.coe_mul, ← EReal.coe_add]
      _ ≤ (β : EReal) := EReal.coe_le_coe_iff.mpr hce_lt.le
  exact not_le_of_gt hβ_lt hle

private lemma limsup_comp_mul_const_eq (g : ℝ → EReal) {c : ℝ} (hc : 0 < c) :
    limsup (fun ε : ℝ ↦ g (c * ε)) (𝓝[>] (0 : ℝ)) = limsup g (𝓝[>] (0 : ℝ)) := by
  refine le_antisymm ?_ ?_
  · simpa using limsup_coe_mul_add_coe_le (g := g) (r := fun ε ↦ c * ε)
      (c := fun _ ↦ 1) (e := fun _ ↦ 0) (tendsto_nhdsGT_mul_const hc)
      tendsto_const_nhds tendsto_const_nhds
  · have h2 := limsup_coe_mul_add_coe_le (g := fun ε ↦ g (c * ε)) (r := fun ε ↦ c⁻¹ * ε)
      (c := fun _ ↦ 1) (e := fun _ ↦ 0) (tendsto_nhdsGT_mul_const (inv_pos.mpr hc))
      tendsto_const_nhds tendsto_const_nhds
    simpa only [EReal.coe_one, EReal.coe_zero, one_mul, add_zero,
      mul_inv_cancel_left₀ hc.ne'] using h2

/-- Exponential growth rate invariance under index shifting `m ↦ m + n`. -/
lemma expGrowthSup_shift_add (u : ℕ → ℝ≥0∞) (n : ℕ) :
    expGrowthSup (fun m ↦ u (m + n)) = expGrowthSup u := by
  refine le_antisymm ?_ ?_
  · rw [expGrowthSup_le_iff]; intro b hb; induction b with
    | bot => exact absurd hb not_lt_bot
    | top => filter_upwards [eventually_ge_atTop 1] with m hm
             rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hm), EReal.exp_top]; exact le_top
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := EReal.exists_between_coe_real hb
      have hgap : 0 < β - γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hγ_lt)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|γ| * (n : ℝ) / (β - γ))
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (eventually_le_exp hγ_gt)
      filter_upwards [eventually_ge_atTop (max N₀ N₁)] with m hm
      have h1 := hN₁ (m + n) (by omega)
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe] at h1 ⊢
      refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hN₀' : |γ| * (n : ℝ) ≤ (m : ℝ) * (β - γ) := ((div_le_iff₀ hgap).mp hN₀).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_of_max_le_left hm)) hgap.le)
      have hγn : γ * (n : ℝ) ≤ |γ| * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self γ) (Nat.cast_nonneg n)
      push_cast; linarith
  · rw [expGrowthSup_le_iff]; intro b hb; induction b with
    | bot => exact absurd hb not_lt_bot
    | top => filter_upwards [eventually_ge_atTop 1] with k hk
             rw [EReal.top_mul_of_pos (Nat.cast_pos'.mpr hk), EReal.exp_top]; exact le_top
    | coe β =>
      obtain ⟨γ, hγ_gt, hγ_lt⟩ := EReal.exists_between_coe_real hb
      have hgap : 0 < β - γ := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hγ_lt)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge (|γ| * (n : ℝ) / (β - γ))
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (eventually_le_exp hγ_gt)
      filter_upwards [eventually_ge_atTop (max N₀ (N₁ + n))] with k hk
      have hk₀ : N₀ ≤ k := le_of_max_le_left hk
      have hk₁ : N₁ + n ≤ k := le_of_max_le_right hk
      have h1 := hN₁ (k - n) (by omega)
      rw [Nat.sub_add_cancel (by omega), ← EReal.coe_natCast, ← EReal.coe_mul,
        EReal.exp_coe] at h1
      rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.exp_coe]
      refine h1.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hN₀' : |γ| * (n : ℝ) ≤ (k : ℝ) * (β - γ) := ((div_le_iff₀ hgap).mp hN₀).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk₀) hgap.le)
      have hγn : -γ * (n : ℝ) ≤ |γ| * (n : ℝ) :=
        mul_le_mul_of_nonneg_right (neg_le_abs γ) (Nat.cast_nonneg n)
      rw [Nat.cast_sub (by omega)]; linarith

/-- Bound `|∑_{i < n} g (z i)| ≤ n * C` from a uniform pointwise bound `|g y| ≤ C`. -/
lemma abs_sum_range_le_mul {Y : Type*} (g : Y → ℝ) {C : ℝ} (hC : ∀ y : Y, |g y| ≤ C)
    (z : ℕ → Y) (n : ℕ) : |∑ i ∈ Finset.range n, g (z i)| ≤ (n : ℝ) * C := by
  calc |∑ i ∈ Finset.range n, g (z i)|
      ≤ ∑ i ∈ Finset.range n, |g (z i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range n, C := Finset.sum_le_sum fun i _ ↦ hC (z i)
    _ = (n : ℝ) * C := by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]

/-- Bounding a sum over `s.image g` in `ℝ≥0∞` by the indexed sum over `s`. -/
lemma sum_image_le_of_nonneg {ι κ : Type*} [DecidableEq ι] (s : Finset κ) (g : κ → ι)
    (f : ι → ℝ≥0∞) : ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]; exact ih.trans (le_add_of_nonneg_left zero_le)
    · rw [Finset.sum_insert hmem]; exact add_le_add le_rfl ih

end ERealAndGrowthHelpers

section ScaleFunction

/-- A scale function $S : (0, 1) \to (0, \infty)$ satisfies $S(x) > 0$ on $(0, 1)$ and
$\lim_{x \to 0^+} S(\lambda x) / S(x) = 1$ for every $\lambda \in (0, \infty)$. -/
def IsScaleFunction (S : ℝ → ℝ) : Prop :=
  (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < S x) ∧
    ∀ l : ℝ, 0 < l → Tendsto (fun x : ℝ ↦ S (l * x) / S x) (𝓝[>] (0 : ℝ)) (𝓝 1)

/-- Definitional unfolding of `IsScaleFunction`. -/
lemma isScaleFunction_def (S : ℝ → ℝ) :
    IsScaleFunction S =
      ((∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < S x) ∧
        ∀ l : ℝ, 0 < l → Tendsto (fun x : ℝ ↦ S (l * x) / S x) (𝓝[>] (0 : ℝ)) (𝓝 1)) := rfl

/-- Characterization of `IsScaleFunction`. -/
@[simp, grind =]
lemma isScaleFunction_iff {S : ℝ → ℝ} :
    IsScaleFunction S ↔
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < S x) ∧
        ∀ l : ℝ, 0 < l → Tendsto (fun x : ℝ ↦ S (l * x) / S x) (𝓝[>] (0 : ℝ)) (𝓝 1) := Iff.rfl

/-- Positivity of a scale function on `(0, 1)`. -/
theorem IsScaleFunction.pos_of_mem_Ioo {S : ℝ → ℝ} (hS : IsScaleFunction S) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : 0 < S x := hS.1 x hx

/-- For any positive constants `c₁, c₂ > 0`, `S (c₁ * ε) / S (c₂ * ε) → 1` as `ε → 0⁺`. -/
theorem IsScaleFunction.tendsto_div_mul {S : ℝ → ℝ} (hS : IsScaleFunction S) {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    Tendsto (fun ε : ℝ ↦ S (c₁ * ε) / S (c₂ * ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hcomp := (hS.2 (c₁ / c₂) (div_pos hc₁ hc₂)).comp (tendsto_nhdsGT_mul_const hc₂)
  have heq : (fun ε : ℝ ↦ S (c₁ / c₂ * (c₂ * ε)) / S (c₂ * ε)) =
      fun ε : ℝ ↦ S (c₁ * ε) / S (c₂ * ε) := funext fun ε ↦ by
    rw [← mul_assoc, div_mul_cancel₀ _ hc₂.ne']
  rwa [Function.comp_def, heq] at hcomp

/-- Eventually as `ε → 0⁺`, `0 < S (c * ε)` for any `c > 0`. -/
theorem IsScaleFunction.eventually_pos_mul {S : ℝ → ℝ} (hS : IsScaleFunction S) {c : ℝ}
    (hc : 0 < c) : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < S (c * ε) := by
  filter_upwards [Ioo_mem_nhdsGT (inv_pos.mpr hc)] with ε hε
  refine hS.1 (c * ε) ⟨mul_pos hc hε.1, ?_⟩
  calc c * ε < c * c⁻¹ := mul_lt_mul_of_pos_left hε.2 hc
    _ = 1 := mul_inv_cancel₀ hc.ne'

/-- Transferring scaled `limsup` upper bounds across constant scale multiples. -/
lemma limsup_scale_div_le_of_bound {S : ℝ → ℝ} (hS : IsScaleFunction S)
    {g₁ g₂ : ℝ → EReal} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {err : ℝ → ℝ}
    (herr : Tendsto err (𝓝[>] (0 : ℝ)) (𝓝 0)) (C : ℝ)
    (hbound : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      g₁ (c₁ * ε) ≤
        ((|S (c₁ * ε)| * err ε + |S (c₁ * ε) - S (c₂ * ε)| * C : ℝ) : EReal) +
          g₂ (c₂ * ε)) :
    limsup (fun ε : ℝ ↦ g₁ ε / (S ε : EReal)) (𝓝[>] (0 : ℝ)) ≤
      limsup (fun ε : ℝ ↦ g₂ ε / (S ε : EReal)) (𝓝[>] (0 : ℝ)) := by
  rw [← limsup_comp_mul_const_eq (fun ε ↦ g₁ ε / (S ε : EReal)) hc₁]
  have hsc : Tendsto (fun ε : ℝ ↦ S (c₂ * ε) / S (c₁ * ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
    hS.tendsto_div_mul hc₂ hc₁
  have herr_tot : Tendsto (fun ε : ℝ ↦ err ε + |1 - S (c₂ * ε) / S (c₁ * ε)| * C)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ (1 : ℝ) - S (c₂ * ε) / S (c₁ * ε))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 - 1)) := tendsto_const_nhds.sub hsc
    norm_num at h0; simpa using herr.add (h0.abs.mul_const C)
  refine le_trans ?_ (limsup_coe_mul_add_coe_le (tendsto_nhdsGT_mul_const hc₂) hsc herr_tot)
  refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [hbound, hS.eventually_pos_mul hc₁, hS.eventually_pos_mul hc₂] with ε hb hS₁ hS₂
  calc g₁ (c₁ * ε) / (S (c₁ * ε) : EReal)
      ≤ (((|S (c₁ * ε)| * err ε + |S (c₁ * ε) - S (c₂ * ε)| * C : ℝ) : EReal) +
          g₂ (c₂ * ε)) / (S (c₁ * ε) : EReal) := ereal_div_coe_le_div_coe hb hS₁
    _ = ((|S (c₁ * ε)| * err ε + |S (c₁ * ε) - S (c₂ * ε)| * C : ℝ) : EReal) /
          (S (c₁ * ε) : EReal) + g₂ (c₂ * ε) / (S (c₁ * ε) : EReal) := by
        rw [ereal_div_coe_eq_mul_inv _ hS₁.ne', ereal_div_coe_eq_mul_inv _ hS₁.ne',
          ereal_div_coe_eq_mul_inv _ hS₁.ne', ereal_add_mul_coe_of_pos _ _ (inv_pos.mpr hS₁)]
    _ = ((S (c₂ * ε) / S (c₁ * ε) : ℝ) : EReal) * (g₂ (c₂ * ε) / (S (c₂ * ε) : EReal)) +
          ((err ε + |1 - S (c₂ * ε) / S (c₁ * ε)| * C : ℝ) : EReal) := by
        rw [add_comm, ereal_div_coe_mul_scale hS₂.ne' hS₁.ne']
        congr 1; rw [← EReal.coe_div]; congr 1
        have hsub_div :
            |S (c₁ * ε) - S (c₂ * ε)| / S (c₁ * ε) = |1 - S (c₂ * ε) / S (c₁ * ε)| := by
          calc |S (c₁ * ε) - S (c₂ * ε)| / S (c₁ * ε)
              = |S (c₁ * ε) - S (c₂ * ε)| / |S (c₁ * ε)| := by rw [abs_of_pos hS₁]
            _ = |(S (c₁ * ε) - S (c₂ * ε)) / S (c₁ * ε)| := (abs_div _ _).symm
            _ = |1 - S (c₂ * ε) / S (c₁ * ε)| := by rw [sub_div, div_self hS₁.ne']
        rw [abs_of_pos hS₁, add_div, mul_div_cancel_left₀ _ hS₁.ne', mul_div_right_comm, hsub_div]

end ScaleFunction

section ClassicalScaledPressure

variable {X : Type*} [PseudoMetricSpace X]

/-- Classical scale-weighted `(n, ε)`-spanning partition sum $Spa_{n,\varepsilon}(X, T, f, S)$. -/
noncomputable def scaledSpanSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  Dynamics.metricBowenSpanSum T f Set.univ (S ε) ε n

/-- Definitional unfolding of `scaledSpanSum`. -/
lemma scaledSpanSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε : ℝ) :
    scaledSpanSum T f S n ε = Dynamics.metricBowenSpanSum T f Set.univ (S ε) ε n := rfl

/-- Classical scale-weighted `(n, ε)`-separated partition sum $Sep_{n,\varepsilon}(X, T, f, S)$. -/
noncomputable def scaledSepSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  Dynamics.metricBowenSepSum T f Set.univ (S ε) ε n

/-- Definitional unfolding of `scaledSepSum`. -/
lemma scaledSepSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε : ℝ) :
    scaledSepSum T f S n ε = Dynamics.metricBowenSepSum T f Set.univ (S ε) ε n := rfl

/-- Classical scaled topological pressure $Sdim(X, T, f, S)$. -/
noncomputable def sdim (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦ expGrowthSup (fun n ↦ scaledSpanSum T f S n ε) / (S ε : EReal))
    (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `sdim`. -/
lemma sdim_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) :
    sdim T f S =
      limsup (fun ε : ℝ ↦ expGrowthSup (fun n ↦ scaledSpanSum T f S n ε) / (S ε : EReal))
        (𝓝[>] (0 : ℝ)) := rfl

/-- Equivalence of the spanning and separated definitions of $Sdim(X, T, f, S)$. -/
theorem sdim_eq_sep {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (f : C(Y, ℝ))
    {S : ℝ → ℝ} (hS : IsScaleFunction S) :
    sdim T f S =
      limsup (fun ε : ℝ ↦ expGrowthSup (fun n ↦ scaledSepSum T f S n ε) / (S ε : EReal))
        (𝓝[>] (0 : ℝ)) := by
  refine le_antisymm ?_ ?_
  · refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with ε hε
    refine ereal_div_coe_le_div_coe (expGrowthSup_monotone fun n ↦ ?_) (hS.1 ε hε)
    exact Dynamics.metricBowenSpanSum_le_metricBowenSepSum T f Set.univ (S ε) hε.1 n
  · obtain ⟨ω, _, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
    obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
    refine limsup_scale_div_le_of_bound hS (by positivity : 0 < (2 : ℝ)) zero_lt_one hω0 C ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    have hpart : ∀ n : ℕ, scaledSepSum T f S n (2 * ε) ≤
        ENNReal.ofReal (Real.exp ((|S (2 * ε)| * ω ε + |S (2 * ε) - S (1 * ε)| * C) * (n : ℝ))) *
          scaledSpanSum T f S n (1 * ε) := fun n ↦ by
      have h1 : Dynamics.metricBowenSepSum T f Set.univ (S (2 * ε)) (2 * ε) n ≤
          ENNReal.ofReal (Real.exp ((n : ℝ) *
            (|S (2 * ε)| * ω ε + |S (2 * ε) - S (1 * ε)| * C))) *
          Dynamics.metricBowenSpanSum T f Set.univ (S (1 * ε)) ε n :=
        Dynamics.metricBowenSepSum_le_exp_mul_metricBowenSpanSum f Set.univ ε n
          hC (fun _ _ hxy ↦ hω_bd hxy)
      simpa [scaledSepSum_def, scaledSpanSum_def, mul_comm (n : ℝ)] using h1
    refine (expGrowthSup_monotone hpart).trans ?_
    have hmul := expGrowthSup_mul_le
      (u := fun n : ℕ ↦
        ENNReal.ofReal (Real.exp ((|S (2 * ε)| * ω ε + |S (2 * ε) - S (1 * ε)| * C) * (n : ℝ))))
      (v := fun n ↦ scaledSpanSum T f S n (1 * ε))
    rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
    exact hmul (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

end ClassicalScaledPressure

section PseudoOrbitScaledPressure

variable {X : Type*} [PseudoMetricSpace X]

/-- The set $PPO_{n,\alpha}(X, T)$ of $n$-periodic $\alpha$-pseudo-orbits in $X^{\mathbb{N}}$. -/
def periodicPseudoOrbitSet (T : X → X) (n : ℕ) (α : ℝ) : Set (ℕ → X) :=
  {x ∈ alphaPseudoOrbitSet T α | ∀ k : ℕ, x (n + k) = x k}

/-- Definitional unfolding of `periodicPseudoOrbitSet`. -/
lemma periodicPseudoOrbitSet_def (T : X → X) (n : ℕ) (α : ℝ) :
    periodicPseudoOrbitSet T n α =
      {x ∈ alphaPseudoOrbitSet T α | ∀ k : ℕ, x (n + k) = x k} := rfl

/-- Membership characterization for `periodicPseudoOrbitSet`. -/
@[simp, grind =]
lemma mem_periodicPseudoOrbitSet_iff {T : X → X} {n : ℕ} {α : ℝ} {x : ℕ → X} :
    x ∈ periodicPseudoOrbitSet T n α ↔
      x ∈ alphaPseudoOrbitSet T α ∧ ∀ k : ℕ, x (n + k) = x k := Iff.rfl

/-- Open sequence `(n, ε)`-spanning predicate on a subset `Y ⊆ X^ℕ`: every `x ∈ Y` is within
`dist (x i) (y i) < ε` for all `i < n` of some `y ∈ F`. -/
def IsSeqBowenSpanning (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (F : Set (ℕ → X)) : Prop :=
  ∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε

/-- Definitional unfolding of `IsSeqBowenSpanning`. -/
lemma isSeqBowenSpanning_def (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (F : Set (ℕ → X)) :
    IsSeqBowenSpanning Y n ε F = (∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε) := rfl

/-- Characterization of `IsSeqBowenSpanning`. -/
@[simp, grind =]
lemma isSeqBowenSpanning_iff {Y : Set (ℕ → X)} {n : ℕ} {ε : ℝ} {F : Set (ℕ → X)} :
    IsSeqBowenSpanning Y n ε F ↔ ∀ x ∈ Y, ∃ y ∈ F, ∀ i < n, dist (x i) (y i) < ε := Iff.rfl

/-- Strict sequence `(n, ε)`-separated predicate on a subset `Y ⊆ X^ℕ`: `E ⊆ Y` and distinct
sequences in `E` separate by `ε < dist (x i) (y i)` at some coordinate `i < n`. -/
def IsSeqBowenSeparated (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (E : Set (ℕ → X)) : Prop :=
  E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i)

/-- Definitional unfolding of `IsSeqBowenSeparated`. -/
lemma isSeqBowenSeparated_def (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) (E : Set (ℕ → X)) :
    IsSeqBowenSeparated Y n ε E =
      (E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i)) := rfl

/-- Characterization of `IsSeqBowenSeparated`. -/
@[simp, grind =]
lemma isSeqBowenSeparated_iff {Y : Set (ℕ → X)} {n : ℕ} {ε : ℝ} {E : Set (ℕ → X)} :
    IsSeqBowenSeparated Y n ε E ↔
      E ⊆ Y ∧ E.Pairwise fun x y ↦ ∃ i < n, ε < dist (x i) (y i) := Iff.rfl

/-- Scale-weighted sequence `(n, ε)`-spanning partition sum on `Y ⊆ X^ℕ`. -/
noncomputable def seqScaledSpanSum (f : X → ℝ) (S : ℝ → ℝ) (Y : Set (ℕ → X)) (n : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (F : Finset (ℕ → X)) (_ : IsSeqBowenSpanning Y n ε F),
    ∑ x ∈ F, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (x i)))

/-- Definitional unfolding of `seqScaledSpanSum`. -/
lemma seqScaledSpanSum_def (f : X → ℝ) (S : ℝ → ℝ) (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) :
    seqScaledSpanSum f S Y n ε =
      ⨅ (F : Finset (ℕ → X)) (_ : IsSeqBowenSpanning Y n ε F),
        ∑ x ∈ F, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (x i))) := rfl

/-- Scale-weighted sequence `(n, ε)`-separated partition sum on `Y ⊆ X^ℕ`. -/
noncomputable def seqScaledSepSum (f : X → ℝ) (S : ℝ → ℝ) (Y : Set (ℕ → X)) (n : ℕ)
    (ε : ℝ) : ℝ≥0∞ :=
  ⨆ (E : Finset (ℕ → X)) (_ : IsSeqBowenSeparated Y n ε E),
    ∑ x ∈ E, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (x i)))

/-- Definitional unfolding of `seqScaledSepSum`. -/
lemma seqScaledSepSum_def (f : X → ℝ) (S : ℝ → ℝ) (Y : Set (ℕ → X)) (n : ℕ) (ε : ℝ) :
    seqScaledSepSum f S Y n ε =
      ⨆ (E : Finset (ℕ → X)) (_ : IsSeqBowenSeparated Y n ε E),
        ∑ x ∈ E, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (x i))) := rfl

/-- Pseudo-orbit scale-weighted `(n, ε)`-spanning partition sum $POSpa_{n,\varepsilon,\alpha}$. -/
noncomputable def poScaledSpanSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ)
    (ε α : ℝ) : ℝ≥0∞ :=
  seqScaledSpanSum f S (alphaPseudoOrbitSet T α) n ε

/-- Definitional unfolding of `poScaledSpanSum`. -/
lemma poScaledSpanSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε α : ℝ) :
    poScaledSpanSum T f S n ε α = seqScaledSpanSum f S (alphaPseudoOrbitSet T α) n ε := rfl

/-- Pseudo-orbit scale-weighted `(n, ε)`-separated partition sum $POSep_{n,\varepsilon,\alpha}$. -/
noncomputable def poScaledSepSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ)
    (ε α : ℝ) : ℝ≥0∞ :=
  seqScaledSepSum f S (alphaPseudoOrbitSet T α) n ε

/-- Definitional unfolding of `poScaledSepSum`. -/
lemma poScaledSepSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε α : ℝ) :
    poScaledSepSum T f S n ε α = seqScaledSepSum f S (alphaPseudoOrbitSet T α) n ε := rfl

/-- Periodic pseudo-orbit scale-weighted `(n, ε)`-spanning partition sum
$PPOSpa_{n,\varepsilon,\alpha}$. -/
noncomputable def ppoScaledSpanSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ)
    (ε α : ℝ) : ℝ≥0∞ :=
  seqScaledSpanSum f S (periodicPseudoOrbitSet T n α) n ε

/-- Definitional unfolding of `ppoScaledSpanSum`. -/
lemma ppoScaledSpanSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε α : ℝ) :
    ppoScaledSpanSum T f S n ε α = seqScaledSpanSum f S (periodicPseudoOrbitSet T n α) n ε := rfl

/-- Periodic pseudo-orbit scale-weighted `(n, ε)`-separated partition sum
$PPOSep_{n,\varepsilon,\alpha}$. -/
noncomputable def ppoScaledSepSum (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ)
    (ε α : ℝ) : ℝ≥0∞ :=
  seqScaledSepSum f S (periodicPseudoOrbitSet T n α) n ε

/-- Definitional unfolding of `ppoScaledSepSum`. -/
lemma ppoScaledSepSum_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) (n : ℕ) (ε α : ℝ) :
    ppoScaledSepSum T f S n ε α = seqScaledSepSum f S (periodicPseudoOrbitSet T n α) n ε := rfl

/-- Scaled pressure with respect to pseudo-orbits $PSdim(X, T, f, S)$. -/
noncomputable def psdim (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦
    (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ poScaledSpanSum T f S n ε α)) / (S ε : EReal))
    (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `psdim`. -/
lemma psdim_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) :
    psdim T f S =
      limsup (fun ε : ℝ ↦
        (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ poScaledSpanSum T f S n ε α)) /
          (S ε : EReal))
        (𝓝[>] (0 : ℝ)) := rfl

/-- Scaled pressure with respect to periodic pseudo-orbits $PPSdim(X, T, f, S)$. -/
noncomputable def ppsdim (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) : EReal :=
  limsup (fun ε : ℝ ↦
    (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ ppoScaledSpanSum T f S n ε α)) / (S ε : EReal))
    (𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `ppsdim`. -/
lemma ppsdim_def (T : X → X) (f : X → ℝ) (S : ℝ → ℝ) :
    ppsdim T f S =
      limsup (fun ε : ℝ ↦
        (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ ppoScaledSpanSum T f S n ε α)) /
          (S ε : EReal))
        (𝓝[>] (0 : ℝ)) := rfl

private lemma seqScaledSepSum_le_exp_mul_seqScaledSpanSum {Y : Type*} [PseudoMetricSpace Y]
    (f : C(Y, ℝ)) (S : ℝ → ℝ) (Z : Set (ℕ → Y)) (n : ℕ) {ε osc C : ℝ}
    (hC : ∀ x : Y, |f x| ≤ C) (hosc : ∀ ⦃x y : Y⦄, dist x y ≤ ε → |f x - f y| ≤ osc) :
    seqScaledSepSum f S Z n (2 * ε) ≤
      ENNReal.ofReal (Real.exp ((|S (2 * ε)| * osc + |S (2 * ε) - S ε| * C) * (n : ℝ))) *
        seqScaledSpanSum f S Z n ε := by
  classical
  let K : ℝ≥0∞ :=
    ENNReal.ofReal (Real.exp ((|S (2 * ε)| * osc + |S (2 * ε) - S ε| * C) * (n : ℝ)))
  have hK_nz : K ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  rw [← ENNReal.inv_mul_le_iff hK_nz ENNReal.ofReal_ne_top, seqScaledSpanSum_def]
  refine le_iInf₂ fun G hG ↦ ?_
  rw [ENNReal.inv_mul_le_iff hK_nz ENNReal.ofReal_ne_top, seqScaledSepSum_def]
  refine iSup₂_le fun E hE ↦ ?_
  have hex : ∀ x : ℕ → Y, ∃ y : ℕ → Y, x ∈ E → y ∈ G ∧ ∀ i < n, dist (x i) (y i) < ε := fun x ↦ by
    by_cases hx : x ∈ E
    · obtain ⟨y, hy, hd⟩ := hG x (hE.1 hx); exact ⟨y, fun _ ↦ ⟨hy, hd⟩⟩
    · exact ⟨x, fun h ↦ absurd h hx⟩
  choose φ hφ using hex
  have hinj : Set.InjOn φ (E : Set (ℕ → Y)) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    by_contra hne
    obtain ⟨i, hi, hsep⟩ := hE.2 hx₁ hx₂ hne
    have htri := dist_triangle (x₁ i) (φ x₁ i) (x₂ i)
    rw [dist_comm (φ x₁ i) (x₂ i)] at htri
    linarith [(hφ x₁ hx₁).2 i hi, show dist (x₂ i) (φ x₁ i) < ε from heq ▸ (hφ x₂ hx₂).2 i hi]
  have hpt : ∀ x ∈ E,
      ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range n, f (x i))) ≤
        K * ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (φ x i))) := fun x hx ↦ by
    dsimp only [K]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiff_sum :
        |∑ i ∈ Finset.range n, f (x i) - ∑ i ∈ Finset.range n, f (φ x i)| ≤ (n : ℝ) * osc := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ i ∈ Finset.range n, (f (x i) - f (φ x i))|
          ≤ ∑ i ∈ Finset.range n, |f (x i) - f (φ x i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.range n, osc := Finset.sum_le_sum fun i hi ↦
            hosc ((hφ x hx).2 i (Finset.mem_range.mp hi)).le
        _ = (n : ℝ) * osc := by rw [Finset.sum_const, Finset.card_range, _root_.nsmul_eq_mul]
    have h1 : S (2 * ε) * (∑ i ∈ Finset.range n, f (x i) - ∑ i ∈ Finset.range n, f (φ x i)) ≤
        |S (2 * ε)| * ((n : ℝ) * osc) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul]; exact mul_le_mul_of_nonneg_left hdiff_sum (abs_nonneg _)
    have h2 : (S (2 * ε) - S ε) * ∑ i ∈ Finset.range n, f (φ x i) ≤
        |S (2 * ε) - S ε| * ((n : ℝ) * C) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_range_le_mul f hC (φ x) n) (abs_nonneg _)
    linarith
  calc ∑ x ∈ E, ENNReal.ofReal (Real.exp (S (2 * ε) * ∑ i ∈ Finset.range n, f (x i)))
      ≤ ∑ x ∈ E, K * ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (φ x i))) :=
        Finset.sum_le_sum hpt
    _ = K * ∑ y ∈ E.image φ, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (y i))) := by
        rw [Finset.mul_sum, Finset.sum_image fun a ha b hb hab ↦ hinj ha hb hab]
    _ ≤ K * ∑ y ∈ G, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (y i))) := by
        gcongr; intro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact (hφ x hx).1

/-- Uniform cardinality bound on `(n, ε)`-separated sets in `ℕ → Y` for compact `Y`. -/
lemma isSeqBowenSeparated_card_le {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (Z : Set (ℕ → Y)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ E : Finset (ℕ → Y), IsSeqBowenSeparated Z n ε E → E.card ≤ K := by
  classical
  by_cases hY : Nonempty Y
  · obtain ⟨l, _, cell, rep, hcell⟩ := exists_finite_ball_partition (X := Y) (half_pos hε)
    refine ⟨l ^ n, fun E hE ↦ ?_⟩
    let sig : (ℕ → Y) → (Fin n → Fin l) := fun x i ↦ cell (x i.1)
    have hinj : Set.InjOn sig (E : Set (ℕ → Y)) := fun x hx y hy hxy ↦ by
      by_contra hne
      obtain ⟨i, hi, hdist⟩ := hE.2 hx hy hne
      have heq : cell (x i) = cell (y i) := congrFun hxy ⟨i, hi⟩
      have htri := dist_triangle (x i) (rep (cell (x i))) (y i)
      rw [dist_comm (rep (cell (x i))) (y i)] at htri
      linarith [hcell (x i), show dist (y i) (rep (cell (x i))) < ε / 2 from heq ▸ hcell (y i)]
    simpa [Fintype.card_fun, Fintype.card_fin] using
      Finset.card_le_card_of_injOn sig (fun _ _ ↦ mem_univ _) hinj
  · refine ⟨1, fun E _ ↦ Finset.card_le_one.mpr fun x _ _ _ ↦ False.elim (hY ⟨x 0⟩)⟩

/-- Existence of a maximal finite `(n, ε)`-separated subset of `Z ⊆ ℕ → Y`, which also
`(n, ε)`-spans `Z` non-strictly. -/
lemma exists_maximal_isSeqBowenSeparated {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (Z : Set (ℕ → Y)) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ E : Finset (ℕ → Y), IsSeqBowenSeparated Z n ε E ∧
      ∀ x ∈ Z, ∃ y ∈ E, ∀ i < n, dist (x i) (y i) ≤ ε := by
  classical
  obtain ⟨K, hK⟩ := isSeqBowenSeparated_card_le Z n hε
  let S : Set ℕ := {k : ℕ | ∃ E : Finset (ℕ → Y), IsSeqBowenSeparated Z n ε E ∧ E.card = k}
  have hS_ne : S.Nonempty := ⟨0, ∅, ⟨Finset.coe_empty ▸ Set.empty_subset Z, by simp⟩, rfl⟩
  have hS_bdd : BddAbove S := ⟨K, fun k ⟨E, hE, heq⟩ ↦ heq ▸ hK E hE⟩
  obtain ⟨E, hE_sep, hE_card⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨E, hE_sep, fun x hxZ ↦ ?_⟩
  by_contra! hnot
  have hx_not_mem : x ∉ E := fun hxE ↦ by
    obtain ⟨i, _, hi⟩ := hnot x hxE; rw [dist_self] at hi; linarith
  have h_ins : IsSeqBowenSeparated Z n ε (↑(insert x E) : Set (ℕ → Y)) := by
    rw [Finset.coe_insert]
    refine ⟨Set.insert_subset_iff.mpr ⟨hxZ, hE_sep.1⟩, Set.pairwise_insert.mpr ⟨hE_sep.2, ?_⟩⟩
    intro y hy _; obtain ⟨i, hi, hdist⟩ := hnot y hy
    exact ⟨⟨i, hi, hdist⟩, ⟨i, hi, by rwa [dist_comm]⟩⟩
  have hle : (insert x E).card ≤ sSup S := le_csSup hS_bdd ⟨insert x E, h_ins, rfl⟩
  rw [Finset.card_insert_of_notMem hx_not_mem, hE_card] at hle; omega

private lemma seqScaledSpanSum_le_exp_mul_seqScaledSepSum {Y : Type*} [MetricSpace Y]
    [CompactSpace Y] (f : C(Y, ℝ)) (S : ℝ → ℝ) (Z : Set (ℕ → Y)) (n : ℕ) {ε C : ℝ}
    (hε : 0 < ε) (hC : ∀ x : Y, |f x| ≤ C) :
    seqScaledSpanSum f S Z n ε ≤
      ENNReal.ofReal (Real.exp ((|S ε - S (ε / 2)| * C) * (n : ℝ))) *
        seqScaledSepSum f S Z n (ε / 2) := by
  obtain ⟨E, hE_sep, hE_span⟩ := exists_maximal_isSeqBowenSeparated Z n (half_pos hε)
  have hspan_eps : IsSeqBowenSpanning Z n ε E := fun x hx ↦ by
    obtain ⟨y, hyE, hd⟩ := hE_span x hx
    exact ⟨y, hyE, fun i hi ↦ (hd i hi).trans_lt (half_lt_self hε)⟩
  let K : ℝ≥0∞ := ENNReal.ofReal (Real.exp ((|S ε - S (ε / 2)| * C) * (n : ℝ)))
  have hpt : ∀ y ∈ E,
      ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (y i))) ≤
        K * ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ i ∈ Finset.range n, f (y i))) := fun y _ ↦ by
    dsimp only [K]; rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have h1 : (S ε - S (ε / 2)) * ∑ i ∈ Finset.range n, f (y i) ≤
        |S ε - S (ε / 2)| * ((n : ℝ) * C) :=
      (le_abs_self _).trans <| by
        rw [_root_.abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_sum_range_le_mul f hC y n) (abs_nonneg _)
    linarith
  calc seqScaledSpanSum f S Z n ε
      ≤ ∑ y ∈ E, ENNReal.ofReal (Real.exp (S ε * ∑ i ∈ Finset.range n, f (y i))) :=
        iInf₂_le E hspan_eps
    _ ≤ K * ∑ y ∈ E, ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ i ∈ Finset.range n, f (y i))) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hpt
    _ ≤ K * seqScaledSepSum f S Z n (ε / 2) := by
        gcongr
        exact le_iSup₂ (f := fun (v : Finset (ℕ → Y)) (_ : IsSeqBowenSeparated Z n (ε / 2) v) ↦
          ∑ y ∈ v, ENNReal.ofReal (Real.exp (S (ε / 2) * ∑ i ∈ Finset.range n, f (y i))))
          E hE_sep

private lemma ereal_le_of_forall_pos_le_add {a b : EReal}
    (h : ∀ η : ℝ, 0 < η → a ≤ b + (η : EReal)) : a ≤ b := by
  cases a <;> cases b <;> try exact le_rfl
  · exact bot_le
  · exact bot_le
  · have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
    exact absurd h1 (not_le_of_gt (EReal.bot_lt_coe _))
  · rw [EReal.coe_le_coe_iff]; by_contra hlt; push Not at hlt; rename_i r s
    have h1 := h ((r - s) / 2) (half_pos (sub_pos.mpr hlt))
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h1; linarith
  · exact le_top
  · have h1 := h 1 zero_lt_one; rw [EReal.bot_add] at h1
    exact absurd h1 (not_le_of_gt ((EReal.bot_lt_coe (0 : ℝ)).trans (EReal.coe_lt_top 0)))
  · rename_i s; have h1 := h 1 zero_lt_one; rw [← EReal.coe_add] at h1
    exact absurd h1 (not_le_of_gt (EReal.coe_lt_top (s + 1)))

private lemma ereal_le_const_add_iInf₂ {ι : Type*} {P : ι → Prop} (_hne : ∃ x, P x)
    {a : EReal} (c : ℝ) {f : ι → EReal} (h : ∀ x, P x → a ≤ (c : EReal) + f x) :
    a ≤ (c : EReal) + ⨅ (x : ι) (_ : P x), f x := by
  have hlt_imp : ∀ M : ℝ, (⨅ (x : ι) (_ : P x), f x) < (M : EReal) →
      a ≤ ((c + M : ℝ) : EReal) := fun M hlt ↦ by
    obtain ⟨x, hx1⟩ := iInf_lt_iff.mp hlt; obtain ⟨hx, hx2⟩ := iInf_lt_iff.mp hx1
    exact (h x hx).trans ((add_le_add le_rfl hx2.le).trans_eq (EReal.coe_add c M).symm)
  cases hinf : ⨅ (x : ι) (_ : P x), f x with
  | top => rw [EReal.add_top_of_ne_bot (EReal.coe_ne_bot c)]; exact le_top
  | bot =>
    rw [EReal.add_bot]
    have hM : ∀ M : ℝ, a ≤ (M : EReal) := fun M ↦ by
      have := hlt_imp (M - c) (hinf ▸ EReal.bot_lt_coe (M - c)); rwa [add_sub_cancel] at this
    cases ha : a with
    | bot => exact le_rfl
    | coe r => have := hM (r - 1); rw [ha, EReal.coe_le_coe_iff] at this; linarith
    | top => exact absurd (hM 0) (by rw [ha]; exact not_le_of_gt (EReal.coe_lt_top 0))
  | coe s =>
    refine ereal_le_of_forall_pos_le_add fun κ hκ ↦ ?_
    rw [← EReal.coe_add, ← EReal.coe_add, add_assoc]
    exact hlt_imp (s + κ) (by rw [hinf, EReal.coe_lt_coe_iff]; linarith)

private lemma limsup_seqScaledSpanSum_eq_sep {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    (f : C(Y, ℝ)) {S : ℝ → ℝ} (hS : IsScaleFunction S) (Z : ℝ → ℕ → Set (ℕ → Y)) :
    limsup (fun ε : ℝ ↦
      (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ seqScaledSpanSum f S (Z α n) n ε)) /
        (S ε : EReal)) (𝓝[>] (0 : ℝ)) =
    limsup (fun ε : ℝ ↦
      (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ seqScaledSepSum f S (Z α n) n ε)) /
        (S ε : EReal)) (𝓝[>] (0 : ℝ)) := by
  obtain ⟨ω, _, hω0, hω_bd⟩ := Dynamics.exists_uniform_osc_tendsto_zero f
  obtain ⟨C, _, hC⟩ := Dynamics.exists_abs_le_of_continuous f
  refine le_antisymm ?_ ?_
  · refine limsup_scale_div_le_of_bound hS zero_lt_one (by positivity : 0 < (1 / 2 : ℝ))
      tendsto_const_nhds C ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [one_mul, mul_zero, zero_add]
    refine ereal_le_const_add_iInf₂ ⟨1, zero_lt_one⟩ _ fun α hα ↦
      (iInf₂_le α hα).trans ?_
    refine (expGrowthSup_monotone fun n ↦
      seqScaledSpanSum_le_exp_mul_seqScaledSepSum f S (Z α n) n hε hC).trans ?_
    have hmul := expGrowthSup_mul_le
      (u := fun n : ℕ ↦ ENNReal.ofReal (Real.exp ((|S ε - S ((1 / 2) * ε)| * C) * (n : ℝ))))
      (v := fun n ↦ seqScaledSepSum f S (Z α n) n ((1 / 2) * ε))
    rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
    have heq : (1 / 2 : ℝ) * ε = ε / 2 := by ring
    rw [heq] at hmul
    rw [heq]
    exact hmul (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))
  · refine limsup_scale_div_le_of_bound hS (by positivity : 0 < (2 : ℝ)) zero_lt_one hω0 C ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    rw [one_mul]
    refine ereal_le_const_add_iInf₂ ⟨1, zero_lt_one⟩ _ fun α hα ↦
      (iInf₂_le α hα).trans ?_
    refine (expGrowthSup_monotone fun n ↦
      seqScaledSepSum_le_exp_mul_seqScaledSpanSum f S (Z α n) n hC
        (fun _ _ hxy ↦ hω_bd hxy)).trans ?_
    have hmul := expGrowthSup_mul_le
      (u := fun n : ℕ ↦
        ENNReal.ofReal (Real.exp ((|S (2 * ε)| * ω ε + |S (2 * ε) - S ε| * C) * (n : ℝ))))
      (v := fun n ↦ seqScaledSpanSum f S (Z α n) n ε)
    rw [Dynamics.expGrowthSup_ofReal_exp] at hmul
    exact hmul (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))

/-- Equivalence of the spanning and separated definitions of $PSdim(X, T, f, S)$. -/
theorem psdim_eq_sep {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (f : C(Y, ℝ))
    {S : ℝ → ℝ} (hS : IsScaleFunction S) :
    psdim T f S =
      limsup (fun ε : ℝ ↦
        (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ poScaledSepSum T f S n ε α)) /
          (S ε : EReal))
        (𝓝[>] (0 : ℝ)) :=
  limsup_seqScaledSpanSum_eq_sep f hS (fun α _ ↦ alphaPseudoOrbitSet T α)

/-- Equivalence of the spanning and separated definitions of $PPSdim(X, T, f, S)$. -/
theorem ppsdim_eq_sep {Y : Type*} [MetricSpace Y] [CompactSpace Y] (T : Y → Y) (f : C(Y, ℝ))
    {S : ℝ → ℝ} (hS : IsScaleFunction S) :
    ppsdim T f S =
      limsup (fun ε : ℝ ↦
        (⨅ (α : ℝ) (_ : 0 < α), expGrowthSup (fun n ↦ ppoScaledSepSum T f S n ε α)) /
          (S ε : EReal))
        (𝓝[>] (0 : ℝ)) :=
  limsup_seqScaledSpanSum_eq_sep f hS (fun α n ↦ periodicPseudoOrbitSet T n α)

end PseudoOrbitScaledPressure


end Papers.arxiv_2305_04057
