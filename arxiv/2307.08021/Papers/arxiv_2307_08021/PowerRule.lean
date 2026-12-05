module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangzhou Cai, "Local weighted topological
   pressure", arXiv:2307.08021, https://arxiv.org/abs/2307.08021, DOI:
   https://doi.org/10.1063/5.0195440. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08021.BasicProperties

import PaperLib.Dynamics.BirkhoffSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.EReal.Operations

/-!
# Power Rule for Local Weighted Topological Pressure

Formalization of Proposition 2.6 of Fangzhou Cai, *Local weighted topological
pressure*, `arXiv:2307.08021` (J. Math. Phys. 2024), under standard Lean axioms: for any factor
tower $(X_i, T_i)_{i=0}^m$ with compact $X_0$, valid weights $\mathbf{a}$, open covers
$\mathcal{U}_i$, subset $Z \subseteq X_0$, continuous potential $f \in C(X_0, \mathbb{R})$, and
integer $M \ge 1$,
$$P^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) =
  \frac{1}{M} P^{\mathbf{a}}(T_1^M, Z, \{(\mathcal{U}_i)_0^{M-1}\}, S_M f),$$
$$P_W^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) =
  \frac{1}{M} P_W^{\mathbf{a}}(T_1^M, Z, \{(\mathcal{U}_i)_0^{M-1}\}, S_M f).$$

## Main declarations

- `Papers.arxiv_2307_08021.localWeightedPressure_iterate`: Proposition 2.6 for $P^{\mathbf{a}}$.
- `Papers.arxiv_2307_08021.avgLocalWeightedPressure_iterate`: Proposition 2.6 for
  $P_W^{\mathbf{a}}$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.08021`):
- Lines 276–313 (Proposition 2.6):
  `localWeightedPressure_iterate`, `avgLocalWeightedPressure_iterate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08021

open Dynamics Filter Finset Function MeasureTheory Set
open scoped ENNReal Topology

private lemma sInf_coe_zero_scale {M₁ M₂ : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hiff : ∀ s : ℝ, M₁ s = 0 ↔ M₂ (c * s) = 0) :
    sInf {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} =
      (((1 / c : ℝ) : EReal)) * sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M₂ t = 0} := by
  have hinv_pos : 0 < 1 / c := one_div_pos.mpr hc
  have hcancel : ∀ z : EReal, ((c : EReal) * (((1 / c : ℝ) : EReal) * z)) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hinv_pos, EReal.coe_mul_bot_of_pos hc]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1; field_simp [hc.ne']
    | top => rw [EReal.coe_mul_top_of_pos hinv_pos, EReal.coe_mul_top_of_pos hc]
  have hcancel' : ∀ z : EReal, (((1 / c : ℝ) : EReal) * ((c : EReal) * z)) = z := fun z ↦ by
    induction z using EReal.rec with
    | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.coe_mul_bot_of_pos hinv_pos]
    | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul]; congr 1; field_simp [hc.ne']
    | top => rw [EReal.coe_mul_top_of_pos hc, EReal.coe_mul_top_of_pos hinv_pos]
  have hmono : ∀ {x y : EReal}, x ≤ y →
      (((1 / c : ℝ) : EReal) * x) ≤ (((1 / c : ℝ) : EReal) * y) := fun {x y} hxy ↦
    mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr hinv_pos.le)
  have hmono_c : ∀ {x y : EReal}, x ≤ y → ((c : EReal) * x) ≤ ((c : EReal) * y) :=
    fun {x y} hxy ↦ mul_le_mul_of_nonneg_left hxy (EReal.coe_nonneg.mpr hc.le)
  let e : EReal ≃o EReal :=
    { toFun := fun z ↦ (((1 / c : ℝ) : EReal) * z)
      invFun := fun z ↦ ((c : EReal) * z)
      left_inv := hcancel
      right_inv := hcancel'
      map_rel_iff' := fun {x y} ↦
        ⟨fun h ↦ by
          have h' : ((c : EReal) * (((1 / c : ℝ) : EReal) * x)) ≤
              ((c : EReal) * (((1 / c : ℝ) : EReal) * y)) := hmono_c h
          rwa [hcancel, hcancel] at h',
         fun h ↦ hmono h⟩ }
  have himg : {x : EReal | ∃ s : ℝ, x = (s : EReal) ∧ M₁ s = 0} =
      e '' {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M₂ t = 0} := by
    ext x
    constructor
    · rintro ⟨s, rfl, hs⟩
      refine ⟨((c * s : ℝ) : EReal), ⟨c * s, rfl, (hiff s).mp hs⟩, ?_⟩
      change (((1 / c : ℝ) : EReal) * ((c * s : ℝ) : EReal)) = (s : EReal)
      rw [← EReal.coe_mul]; congr 1; field_simp [hc.ne']
    · rintro ⟨_, ⟨t, rfl, ht⟩, rfl⟩
      refine ⟨(1 / c) * t, EReal.coe_mul (1 / c) t, (hiff ((1 / c) * t)).mpr ?_⟩
      have heq : c * ((1 / c) * t) = t := by field_simp [hc.ne']
      rwa [heq]
  rw [himg, sInf_image, ← e.map_iInf₂]
  have heq : ⨅ a ∈ {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M₂ t = 0}, a =
      sInf {x : EReal | ∃ t : ℝ, x = (t : EReal) ∧ M₂ t = 0} := (sInf_eq_iInf).symm
  rw [heq]; rfl

private lemma dynSetCover_iterate_eq {α : Type*} (g : α → α) (𝒱 : Set (Set α))
    {M : ℕ} (hM : 1 ≤ M) (H : ℕ) :
    dynSetCover (g^[M]) (dynSetCover g 𝒱 M) H = dynSetCover g 𝒱 (H * M) := by
  cases H with
  | zero => simp [dynSetCover_zero]
  | succ r =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    have hHM_pos : 0 < (r + 1) * (m' + 1) := by positivity
    obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hHM_pos.ne'
    ext E
    rw [hK, mem_dynSetCover_succ_iff, mem_dynSetCover_succ_iff]
    constructor
    · rintro ⟨W, hW, rfl⟩
      choose V hV hWV using fun l : Fin (r + 1) ↦ mem_dynSetCover_succ_iff.mp (hW l)
      let U_flat : Fin (K + 1) → Set α := fun t ↦
        have ht_lt : t.1 < (r + 1) * (m' + 1) := by omega
        V ⟨t.1 / (m' + 1), Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht_lt)⟩
          ⟨t.1 % (m' + 1), Nat.mod_lt t.1 (Nat.succ_pos m')⟩
      refine ⟨U_flat, fun t ↦ hV _ _, ?_⟩
      ext x; simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx t
        have ht_lt : t.1 < (r + 1) * (m' + 1) := by omega
        let q : Fin (r + 1) := ⟨t.1 / (m' + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht_lt)⟩
        let rem : Fin (m' + 1) := ⟨t.1 % (m' + 1), Nat.mod_lt t.1 (Nat.succ_pos m')⟩
        have h1 := hx q; rw [hWV q, Set.mem_iInter] at h1
        have h2 := h1 rem; simp only [Set.mem_preimage] at h2
        rw [← Function.iterate_mul, ← Function.iterate_add_apply,
          Nat.add_comm, Nat.div_add_mod] at h2
        exact h2
      · intro hx l
        rw [hWV l, Set.mem_iInter]; intro rem
        simp only [Set.mem_preimage]
        have hidx_lt : (m' + 1) * l.1 + rem.1 < K + 1 := by
          have : (m' + 1) * l.1 + rem.1 < (m' + 1) * (r + 1) := by
            have := l.2; have := rem.2; nlinarith
          linarith [show (m' + 1) * (r + 1) = (r + 1) * (m' + 1) by ring]
        have h1 := hx ⟨(m' + 1) * l.1 + rem.1, hidx_lt⟩
        dsimp only [U_flat] at h1
        have hdiv : ((m' + 1) * l.1 + rem.1) / (m' + 1) = l.1 := by
          rw [Nat.mul_add_div (Nat.succ_pos m'), Nat.div_eq_of_lt rem.2, add_zero]
        have hmod : ((m' + 1) * l.1 + rem.1) % (m' + 1) = rem.1 := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt rem.2]
        have hfin_q : (⟨((m' + 1) * l.1 + rem.1) / (m' + 1),
            by rw [hdiv]; exact l.2⟩ : Fin (r + 1)) = l := Fin.ext hdiv
        have hfin_r : (⟨((m' + 1) * l.1 + rem.1) % (m' + 1),
            Nat.mod_lt _ (Nat.succ_pos m')⟩ : Fin (m' + 1)) = rem := Fin.ext hmod
        rw [hfin_q, hfin_r, add_comm, Function.iterate_add_apply, Function.iterate_mul] at h1
        exact h1
    · rintro ⟨U_flat, hU_flat, rfl⟩
      have hbound (l : Fin (r + 1)) (rem : Fin (m' + 1)) :
          (m' + 1) * l.1 + rem.1 < K + 1 := by
        have := l.2; have := rem.2
        have h1 : (m' + 1) * l.1 + rem.1 < (r + 1) * (m' + 1) := by nlinarith
        omega
      let V : Fin (r + 1) → Fin (m' + 1) → Set α := fun l rem ↦
        U_flat ⟨(m' + 1) * l.1 + rem.1, hbound l rem⟩
      refine ⟨fun l ↦ ⋂ rem : Fin (m' + 1), (g^[rem.1]) ⁻¹' V l rem,
        fun l ↦ mem_dynSetCover_succ_iff.mpr ⟨V l, fun rem ↦ hU_flat _, rfl⟩, ?_⟩
      ext x; simp only [Set.mem_iInter, Set.mem_preimage]
      constructor
      · intro hx l rem
        have h1 := hx ⟨(m' + 1) * l.1 + rem.1, hbound l rem⟩
        simpa [V, add_comm, Function.iterate_add_apply, Function.iterate_mul] using h1
      · intro hx t
        have ht_lt : t.1 < (r + 1) * (m' + 1) := by omega
        let l : Fin (r + 1) := ⟨t.1 / (m' + 1),
          Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact ht_lt)⟩
        let rem : Fin (m' + 1) := ⟨t.1 % (m' + 1), Nat.mod_lt t.1 (Nat.succ_pos m')⟩
        have h1 := hx l rem
        dsimp only [V] at h1
        rw [← Function.iterate_mul, ← Function.iterate_add_apply] at h1
        have hdivmod : (m' + 1) * l.1 + rem.1 = t.1 := by
          dsimp [l, rem]; exact Nat.div_add_mod t.1 (m' + 1)
        have hfin : (⟨(m' + 1) * l.1 + rem.1, hbound l rem⟩ : Fin (K + 1)) = t :=
          Fin.ext hdivmod
        rw [hfin] at h1
        have hiter : rem.1 + m'.succ * l.1 = t.1 := by
          change rem.1 + (m' + 1) * l.1 = t.1
          rw [add_comm, hdivmod]
        rwa [hiter] at h1

private lemma coverPreimage_dynSetCover_semiconj {α β : Type*} {π : α → β} {Tα : α → α}
    {Tβ : β → β} (hconj : Function.Semiconj π Tα Tβ) (𝒱 : Set (Set β)) (M : ℕ) :
    coverPreimage π (dynSetCover Tβ 𝒱 M) = dynSetCover Tα (coverPreimage π 𝒱) M := by
  cases M with
  | zero =>
    ext E; simp only [dynSetCover_zero, mem_coverPreimage_iff, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; simp, fun h ↦ ⟨Set.univ, rfl, by simp [h]⟩⟩
  | succ m' =>
    ext E; simp only [mem_dynSetCover_succ_iff, mem_coverPreimage_iff]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, rfl⟩
      refine ⟨fun t ↦ π ⁻¹' V t, fun t ↦ ⟨V t, hV t, rfl⟩, ?_⟩
      rw [Set.preimage_iInter]
      exact Set.iInter_congr fun t ↦ by
        ext z; simp [(hconj.iterate_right t.1 z)]
    · rintro ⟨W, hW, rfl⟩
      choose V hV hVW using hW
      refine ⟨⋂ t : Fin (m' + 1), (Tβ^[t.1]) ⁻¹' V t, ⟨V, hV, rfl⟩, ?_⟩
      rw [Set.preimage_iInter]
      exact Set.iInter_congr fun t ↦ by
        rw [← hVW t]; ext z; simp [(hconj.iterate_right t.1 z)]

private lemma birkhoffSum_iterate_eq {α : Type*} (g : α → α) (f : α → ℝ) (M k : ℕ) (x : α) :
    birkhoffSum (g^[M]) (birkhoffSum g f M) k x = birkhoffSum g f (k * M) x := by
  induction k with
  | zero => simp
  | succ k ih =>
    change (∑ j ∈ Finset.range (k + 1), birkhoffSum g f M ((g^[M])^[j] x)) = _
    rw [Finset.sum_range_succ]
    change birkhoffSum (g^[M]) (birkhoffSum g f M) k x + birkhoffSum g f M ((g^[M])^[k] x) = _
    rw [ih, ← Function.iterate_mul, mul_comm M k, Nat.succ_mul]
    simp [birkhoffSum_add_right]

private lemma dynSetCover_mono_horizon_subset {α : Type*} (g : α → α) (𝒱 : Set (Set α))
    {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {E : Set α} (hE : E ∈ dynSetCover g 𝒱 h₂) :
    ∃ F ∈ dynSetCover g 𝒱 h₁, E ⊆ F := by
  cases h₁ with
  | zero => exact ⟨Set.univ, by simp [dynSetCover_zero], Set.subset_univ _⟩
  | succ r₁ =>
    obtain ⟨r₂, hr₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h₂ ≠ 0)
    rw [hr₂, mem_dynSetCover_succ_iff] at hE
    obtain ⟨W, hW, rfl⟩ := hE
    refine ⟨⋂ t : Fin (r₁ + 1), (g^[t.1]) ⁻¹' W ⟨t.1, by omega⟩,
      mem_dynSetCover_succ_iff.mpr ⟨fun t ↦ W ⟨t.1, by omega⟩, fun t ↦ hW _, rfl⟩,
      fun x hx ↦ Set.mem_iInter.mpr fun t ↦ (Set.mem_iInter.mp hx) ⟨t.1, by omega⟩⟩

private lemma abs_birkhoffSum_sub_le_of_le {X₀ : Type*} [TopologicalSpace X₀] [CompactSpace X₀]
    (T₀ : X₀ → X₀) (f : C(X₀, ℝ)) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (x : X₀) :
    |birkhoffSum T₀ f k₂ x - birkhoffSum T₀ f k₁ x| ≤ ((k₂ - k₁ : ℕ) : ℝ) * ‖f‖ := by
  have hb : birkhoffSum T₀ f k₂ x =
      birkhoffSum T₀ f k₁ x + birkhoffSum T₀ f (k₂ - k₁) (T₀^[k₁] x) := by
    conv_lhs => rw [← Nat.add_sub_of_le hle]
    simp [birkhoffSum_add_right]
  rw [hb, add_sub_cancel_left]
  change |∑ j ∈ Finset.range (k₂ - k₁), f (T₀^[j] (T₀^[k₁] x))| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun _ _ ↦ f.norm_coe_le_norm _).trans_eq (by simp [nsmul_eq_mul]))

private lemma power_rule_step_bounds {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a)
    (𝒰 : ∀ i, Set (Set (X i))) {M : ℕ} (hM : 1 ≤ M) (f : C(X 0, ℝ)) (s : ℝ) :
    (∀ (n : ℕ) {E : Set (X 0)},
      E ∈ weightedCoverJoin ((T 0)^[M]) τ a (fun i ↦ dynSetCover (T i) (𝒰 i) M) n →
      ∃ E' ∈ weightedCoverJoin (T 0) τ a 𝒰 (M * n), E ⊆ E') ∧
    (∀ (n : ℕ) {A : Set (X 0)}, A.Nonempty →
      weightedTermCost (T 0) (a 0) s f (M * n) A ≤
        ENNReal.ofReal (Real.exp (((M : ℝ) * ‖f‖) / a 0)) *
          weightedTermCost ((T 0)^[M]) (a 0) ((M : ℝ) * s)
            (birkhoffSum (T 0) f M) n A) ∧
    (∀ (N₀ : ℕ), ∃ (N₁ : ℕ) (C_rev : ℝ), 0 < C_rev ∧ ∀ (n : ℕ), N₁ ≤ n →
      ∃ n_tilde : ℕ, N₀ ≤ n_tilde ∧
        (∀ {E : Set (X 0)}, E ∈ weightedCoverJoin (T 0) τ a 𝒰 n →
          ∃ E' ∈ weightedCoverJoin ((T 0)^[M]) τ a (fun i ↦ dynSetCover (T i) (𝒰 i) M) n_tilde,
            E ⊆ E') ∧
        (∀ {A : Set (X 0)}, A.Nonempty →
          weightedTermCost ((T 0)^[M]) (a 0) ((M : ℝ) * s)
            (birkhoffSum (T 0) f M) n_tilde A ≤
            ENNReal.ofReal C_rev * weightedTermCost (T 0) (a 0) s f n A)) := by
  have ha₀ : 0 < a 0 := (isValidWeights_iff.mp ha).1
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hbdd_birk (k : ℕ) (A : Set (X 0)) : BddAbove ((birkhoffSum (T 0) f k) '' A) := by
    refine ⟨(k : ℝ) * ‖f‖, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
      (T := T 0) (φ := f) (B := ‖f‖) (n := k) (x := x)
      fun _ _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
  have hbdd_iter (k : ℕ) (A : Set (X 0)) :
      BddAbove ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k) '' A) := by
    refine ⟨((k * M : ℕ) : ℝ) * ‖f‖, ?_⟩
    rintro _ ⟨x, _, rfl⟩
    rw [birkhoffSum_iterate_eq]
    simpa [nsmul_eq_mul] using birkhoffSum_le_nsmul_of_forall_le
      (T := T 0) (φ := f) (B := ‖f‖) (n := k * M) (x := x)
      fun _ _ ↦ (le_abs_self _).trans (f.norm_coe_le_norm _)
  refine ⟨?_, ?_, ?_⟩
  · intro n E hE
    obtain ⟨U, hU, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
    have hstep (i : Fin (m + 1)) :
        ∃ V ∈ dynSetCover (T 0) (coverPreimage (τ i) (𝒰 i)) (weightedHorizon a i (M * n)),
          U i ⊆ V := by
      have hi := hU i
      rw [coverPreimage_dynSetCover_semiconj (hTower.semiconj_tau i),
        dynSetCover_iterate_eq (T 0) _ hM] at hi
      refine dynSetCover_mono_horizon_subset (T 0) _ ?_ hi
      rw [weightedHorizon_def, weightedHorizon_def]
      refine Nat.ceil_le.mpr ?_
      rw [Nat.cast_mul, Nat.cast_mul]
      have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil (weightPrefixSum a i * (n : ℝ)))
        (Nat.cast_nonneg M)
      linarith
    choose V hV hUV using hstep
    exact ⟨⋂ i, V i, mem_weightedCoverJoin_iff.mpr ⟨V, hV, rfl⟩, Set.iInter_mono hUV⟩
  · intro n A hA
    let k₁ := ⌈a 0 * (n : ℝ)⌉₊
    let k₂ := ⌈a 0 * ((M * n : ℕ) : ℝ)⌉₊
    have hk_le : k₂ ≤ k₁ * M := Nat.ceil_le.mpr (by
      rw [Nat.cast_mul, Nat.cast_mul]
      have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil (a 0 * (n : ℝ))) (Nat.cast_nonneg M)
      dsimp only [k₁]; linarith)
    have hk_diff : k₁ * M - k₂ ≤ M := by
      have h1 : (k₁ : ℝ) < a 0 * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : a 0 * ((M * n : ℕ) : ℝ) ≤ (k₂ : ℝ) := Nat.le_ceil _
      rw [Nat.cast_mul] at h2
      have hlt : ((k₁ * M : ℕ) : ℝ) < ((k₂ + M : ℕ) : ℝ) := by push_cast; nlinarith
      have hnat := Nat.cast_lt.mp hlt
      omega
    have hsup_le : sSup ((birkhoffSum (T 0) f k₂) '' A) ≤
        sSup ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k₁) '' A) + (M : ℝ) * ‖f‖ := by
      refine csSup_le (hA.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hd := abs_birkhoffSum_sub_le_of_le (T 0) f hk_le x
      have hiter_le : birkhoffSum (T 0) f (k₁ * M) x ≤
          sSup ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k₁) '' A) := by
        rw [← birkhoffSum_iterate_eq]
        exact le_csSup (hbdd_iter k₁ A) (Set.mem_image_of_mem _ hx)
      have hdiff_le : ((k₁ * M - k₂ : ℕ) : ℝ) * ‖f‖ ≤ (M : ℝ) * ‖f‖ :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_diff) (norm_nonneg f)
      linarith [(abs_le.mp hd).1]
    simp only [weightedTermCost_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hdiv := mul_le_mul_of_nonneg_left hsup_le (one_div_nonneg.mpr ha₀.le)
    have halg : (((M : ℝ) * ‖f‖) / a 0) + (-((M : ℝ) * s) * (n : ℝ) +
        (1 / a 0) * sSup ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k₁) '' A)) =
        -s * ((M * n : ℕ) : ℝ) +
        (1 / a 0) * (sSup ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k₁) '' A) +
          (M : ℝ) * ‖f‖) := by
      rw [Nat.cast_mul]; field_simp [ha₀.ne']; ring
    dsimp only [k₁, k₂] at hdiv halg
    change -s * ((M * n : ℕ) : ℝ) +
      (1 / a 0) * sSup ((birkhoffSum (T 0) f ⌈a 0 * ((M * n : ℕ) : ℝ)⌉₊) '' A) ≤ _
    linarith
  · intro N₀
    let N₁ : ℕ := M * (N₀ + ⌈1 / a 0⌉₊ + 1)
    let L₀ : ℕ := ⌈a 0 * (M : ℝ) + (M : ℝ) + 1⌉₊
    let C_rev : ℝ := Real.exp (|s| * (M : ℝ) * (1 / a 0 + 1) + ((L₀ : ℝ) * ‖f‖) / a 0)
    refine ⟨N₁, C_rev, Real.exp_pos _, fun n hn ↦ ?_⟩
    have hn_ge : (N₀ : ℝ) + 1 / a 0 ≤ (n : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_pos]
      have h1 : (N₀ : ℝ) + 1 / a 0 ≤ ((N₀ + ⌈1 / a 0⌉₊ + 1 : ℕ) : ℝ) := by
        push_cast; linarith [Nat.le_ceil (1 / a 0)]
      have h2 : ((N₁ : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h3 := mul_le_mul_of_nonneg_right h1 hM_pos.le
      dsimp only [N₁] at h2; rw [Nat.cast_mul, mul_comm] at h2
      linarith
    let n_tilde : ℕ := ⌊(n : ℝ) / (M : ℝ) - 1 / a 0⌋₊
    have hnt_ge : N₀ ≤ n_tilde := Nat.le_floor (by linarith)
    have hnt_le : (n_tilde : ℝ) ≤ (n : ℝ) / (M : ℝ) - 1 / a 0 :=
      Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) N₀])
    have hnt_gt : (n : ℝ) / (M : ℝ) - 1 / a 0 - 1 < (n_tilde : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) / (M : ℝ) - 1 / a 0)]
    have hhor_le (i : Fin (m + 1)) :
        weightedHorizon a i n_tilde * M ≤ weightedHorizon a i n := by
      have hSi_ge : a 0 ≤ weightPrefixSum a i := by
        rw [weightPrefixSum_def]
        exact Finset.single_le_sum (fun j _ ↦ (isValidWeights_iff.mp ha).2 j) (by simp)
      have hSi_pos : 0 < weightPrefixSum a i := lt_of_lt_of_le ha₀ hSi_ge
      have h1 : weightPrefixSum a i * (n_tilde : ℝ) + 1 ≤
          weightPrefixSum a i * ((n : ℝ) / (M : ℝ)) := by
        have hm := mul_le_mul_of_nonneg_left hnt_le hSi_pos.le
        have hdiv_ge1 : 1 ≤ weightPrefixSum a i * (1 / a 0) := by
          rw [mul_one_div, le_div_iff₀ ha₀]; linarith
        linarith [show weightPrefixSum a i * ((n : ℝ) / (M : ℝ) - 1 / a 0) =
          weightPrefixSum a i * ((n : ℝ) / (M : ℝ)) - weightPrefixSum a i * (1 / a 0) by ring]
      have hceil_lt : (weightedHorizon a i n_tilde : ℝ) <
          weightPrefixSum a i * ((n : ℝ) / (M : ℝ)) := by
        rw [weightedHorizon_def]
        exact (Nat.ceil_lt_add_one (by positivity)).trans_le h1
      have hmul_lt :
          ((weightedHorizon a i n_tilde * M : ℕ) : ℝ) < (weightedHorizon a i n : ℝ) := by
        rw [Nat.cast_mul]
        have hm := (lt_div_iff₀ hM_pos).mp (by
          simpa [mul_div_assoc] using hceil_lt :
          (weightedHorizon a i n_tilde : ℝ) < (weightPrefixSum a i * (n : ℝ)) / (M : ℝ))
        exact hm.trans_le (by rw [weightedHorizon_def]; exact Nat.le_ceil _)
      exact (Nat.cast_lt.mp hmul_lt).le
    refine ⟨n_tilde, hnt_ge, ?_, ?_⟩
    · intro E hE
      obtain ⟨U, hU, rfl⟩ := mem_weightedCoverJoin_iff.mp hE
      have hstep (i : Fin (m + 1)) :
          ∃ V ∈ dynSetCover ((T 0)^[M])
            (coverPreimage (τ i) (dynSetCover (T i) (𝒰 i) M)) (weightedHorizon a i n_tilde),
            U i ⊆ V := by
        obtain ⟨V, hV, hUV⟩ := dynSetCover_mono_horizon_subset (T 0) _ (hhor_le i) (hU i)
        rw [← dynSetCover_iterate_eq (T 0) _ hM,
          ← coverPreimage_dynSetCover_semiconj (hTower.semiconj_tau i)] at hV
        exact ⟨V, hV, hUV⟩
      choose V hV hUV using hstep
      exact ⟨⋂ i, V i, mem_weightedCoverJoin_iff.mpr ⟨V, hV, rfl⟩, Set.iInter_mono hUV⟩
    · intro A hA
      let k₁ := ⌈a 0 * (n_tilde : ℝ)⌉₊
      let k₂ := ⌈a 0 * (n : ℝ)⌉₊
      have hk_le : k₁ * M ≤ k₂ := by
        simpa [k₁, k₂, weightedHorizon_zero_left] using hhor_le 0
      have hk_diff : k₂ - k₁ * M ≤ L₀ := by
        have h1 : a 0 * (n_tilde : ℝ) ≤ (k₁ : ℝ) := Nat.le_ceil _
        have h2 : (k₂ : ℝ) < a 0 * (n : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
        have h3 : a 0 * (n : ℝ) - a 0 * (M : ℝ) - (M : ℝ) < (k₁ : ℝ) * (M : ℝ) := by
          have hm := mul_lt_mul_of_pos_left hnt_gt (mul_pos ha₀ hM_pos)
          have hrew : (a 0 * (M : ℝ)) * ((n : ℝ) / (M : ℝ) - 1 / a 0 - 1) =
              a 0 * (n : ℝ) - (M : ℝ) - a 0 * (M : ℝ) := by
            field_simp [ha₀.ne', hM_pos.ne']
          rw [hrew] at hm
          linarith [mul_le_mul_of_nonneg_right h1 hM_pos.le]
        have hdiff_lt : ((k₂ - k₁ * M : ℕ) : ℝ) ≤ (L₀ : ℝ) := by
          rw [Nat.cast_sub hk_le, Nat.cast_mul]
          dsimp [L₀]
          linarith [Nat.le_ceil (a 0 * (M : ℝ) + (M : ℝ) + 1)]
        exact Nat.cast_le.mp hdiff_lt
      have hsup_le : sSup ((birkhoffSum ((T 0)^[M]) (birkhoffSum (T 0) f M) k₁) '' A) ≤
          sSup ((birkhoffSum (T 0) f k₂) '' A) + (L₀ : ℝ) * ‖f‖ := by
        refine csSup_le (hA.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        rw [birkhoffSum_iterate_eq]
        have hd := abs_birkhoffSum_sub_le_of_le (T 0) f hk_le x
        have hk₂_le := le_csSup (hbdd_birk k₂ A) (Set.mem_image_of_mem _ hx)
        have hdiff_le : ((k₂ - k₁ * M : ℕ) : ℝ) * ‖f‖ ≤ (L₀ : ℝ) * ‖f‖ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_diff) (norm_nonneg f)
        linarith [(abs_le.mp hd).1]
      have hexp_s : -((M : ℝ) * s) * (n_tilde : ℝ) ≤
          -s * (n : ℝ) + |s| * (M : ℝ) * (1 / a 0 + 1) := by
        have hdiff_n : |(n : ℝ) - (M : ℝ) * (n_tilde : ℝ)| ≤ (M : ℝ) * (1 / a 0 + 1) := by
          rw [abs_le]
          have hu := mul_le_mul_of_nonneg_left hnt_le hM_pos.le
          have hl := mul_lt_mul_of_pos_left hnt_gt hM_pos
          have hrew1 : (M : ℝ) * ((n : ℝ) / (M : ℝ) - 1 / a 0) = (n : ℝ) - (M : ℝ) / a 0 := by
            field_simp [hM_pos.ne']
          have hrew2 : (M : ℝ) * ((n : ℝ) / (M : ℝ) - 1 / a 0 - 1) =
              (n : ℝ) - (M : ℝ) * (1 / a 0 + 1) := by
            field_simp [hM_pos.ne']; ring
          rw [hrew1] at hu; rw [hrew2] at hl
          refine ⟨?_, by linarith⟩
          have hpos_div : 0 ≤ (M : ℝ) / a 0 := by positivity
          have hpos_rhs : 0 ≤ (M : ℝ) * (1 / a 0 + 1) := by positivity
          linarith
        have hprod : -((M : ℝ) * s) * (n_tilde : ℝ) - (-s * (n : ℝ)) =
            s * ((n : ℝ) - (M : ℝ) * (n_tilde : ℝ)) := by ring
        have habs : s * ((n : ℝ) - (M : ℝ) * (n_tilde : ℝ)) ≤
            |s| * |(n : ℝ) - (M : ℝ) * (n_tilde : ℝ)| := by
          rw [← abs_mul]; exact le_abs_self _
        linarith [mul_le_mul_of_nonneg_left hdiff_n (abs_nonneg s)]
      dsimp only [C_rev]
      simp only [weightedTermCost_apply, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hdiv := mul_le_mul_of_nonneg_left hsup_le (one_div_nonneg.mpr ha₀.le)
      have halg : (1 / a 0) * (sSup ((birkhoffSum (T 0) f k₂) '' A) + (L₀ : ℝ) * ‖f‖) =
          (1 / a 0) * sSup ((birkhoffSum (T 0) f k₂) '' A) + ((L₀ : ℝ) * ‖f‖) / a 0 := by
        field_simp [ha₀.ne']
      dsimp only [k₁, k₂] at hdiv halg
      linarith

/-- **Proposition 2.6 (Power Rule for Local Weighted Topological Pressure)**:
for any factor tower $(X_i, T_i)_{i=0}^m$ with compact $X_0$, valid weights $\mathbf{a}$, open
covers $\mathcal{U}_i$, subset $Z \subseteq X_0$, continuous potential $f \in C(X_0, \mathbb{R})$,
and integer $M \ge 1$,
$$P^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) =
  \frac{1}{M} P^{\mathbf{a}}(T_1^M, Z, \{(\mathcal{U}_i)_0^{M-1}\}, S_M f).$$ -/
theorem localWeightedPressure_iterate {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (𝒰 : ∀ i, Set (Set (X i)))
    (Z : Set (X 0)) {M : ℕ} (hM : 1 ≤ M) (f : C(X 0, ℝ)) :
    localWeightedPressure (T 0) τ a 𝒰 Z f =
      (((1 / (M : ℝ) : ℝ) : EReal)) *
        localWeightedPressure ((T 0)^[M]) τ a (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z
          (birkhoffSum (T 0) f M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [localWeightedPressure_def, localWeightedPressure_def]
  refine sInf_coe_zero_scale hM_pos fun s ↦ ?_
  obtain ⟨hfwd_cov, hfwd_cost, hrev⟩ := power_rule_step_bounds hTower ha 𝒰 hM f s
  constructor
  · intro hs0
    rw [localWeightedPressureMeasure_def] at hs0 ⊢
    refine nonpos_iff_eq_zero.mp (iSup_le fun M_idx ↦ ?_)
    obtain ⟨N₁, C_rev, hCrev_pos, hstep⟩ := hrev (M_idx + 1)
    have hpre0 : localWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N₁ + 1) f = 0 :=
      nonpos_iff_eq_zero.mp (hs0 ▸ le_iSup (fun K ↦
        localWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (K + 1) f) N₁)
    have hle : localWeightedPressurePremeasure ((T 0)^[M]) τ a
        (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (M_idx + 1)
          (birkhoffSum (T 0) f M) ≤
        ENNReal.ofReal C_rev * localWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N₁ + 1) f := by
      rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def,
        ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hCrev_pos).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun c ↦ ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hCrev_pos).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun hc ↦ ?_
      rw [isLocalCoverSubcover_iff] at hc
      let m_step (n : ℕ) : ℕ := if hn : N₁ ≤ n then (hstep n hn).choose else 0
      let c' : ℕ → Option (ℕ × Set (X 0)) := fun j ↦
        match c j with
        | none => none
        | some (n, A) =>
          if N₁ ≤ n then some (m_step n, A) else none
      have hc' : IsLocalCoverSubcover ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z (M_idx + 1) c' := by
        rw [isLocalCoverSubcover_iff]
        refine ⟨fun j n' A hj ↦ ?_, ?_⟩
        · dsimp only [c'] at hj
          cases hcj : c j with
          | none => rw [hcj] at hj; cases hj
          | some p =>
            obtain ⟨hn_s, hne, hm, E, hE, hAE⟩ := hc.1 j p.1 p.2 hcj
            have hn : N₁ ≤ p.1 := Nat.le_of_succ_le hn_s
            rw [hcj] at hj; simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            have hm_eq : m_step p.1 = (hstep p.1 hn).choose := by
              simp [m_step, hn]
            rw [hm_eq]
            obtain ⟨hn_t, hcov_t, _⟩ := (hstep p.1 hn).choose_spec
            obtain ⟨E', hE', hEE'⟩ := hcov_t hE
            exact ⟨hn_t, hne, hm, E', hE', hAE.trans hEE'⟩
        · refine hc.2.trans (Set.iUnion_mono fun j ↦ ?_)
          dsimp only [c']
          cases hcj : c j with
          | none => simp
          | some p =>
            have hn : N₁ ≤ p.1 := Nat.le_of_succ_le (hc.1 j p.1 p.2 hcj).1
            simp [hn]
      refine (iInf₂_le_of_le c' hc' le_rfl).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      dsimp only [c']
      cases hcj : c j with
      | none => simp
      | some p =>
        obtain ⟨hn_s, hne, _, _⟩ := hc.1 j p.1 p.2 hcj
        have hn : N₁ ≤ p.1 := Nat.le_of_succ_le hn_s
        have hm_eq : m_step p.1 = (hstep p.1 hn).choose := by
          simp [m_step, hn]
        simp only [hn, ↓reduceIte, Option.elim_some, hm_eq]
        exact (hstep p.1 hn).choose_spec.2.2 hne
    rw [hpre0, mul_zero] at hle; exact hle
  · intro hsM0
    rw [localWeightedPressureMeasure_def] at hsM0 ⊢
    refine nonpos_iff_eq_zero.mp (iSup_le fun N_idx ↦ ?_)
    have hpreM0 : localWeightedPressurePremeasure ((T 0)^[M]) τ a
        (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (N_idx + 1)
          (birkhoffSum (T 0) f M) = 0 :=
      nonpos_iff_eq_zero.mp (hsM0 ▸ le_iSup (fun K ↦
        localWeightedPressurePremeasure ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (K + 1)
            (birkhoffSum (T 0) f M)) N_idx)
    let C_fwd : ℝ := Real.exp (((M : ℝ) * ‖f‖) / a 0)
    have hle : localWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N_idx + 1) f ≤
        ENNReal.ofReal C_fwd * localWeightedPressurePremeasure ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (N_idx + 1)
            (birkhoffSum (T 0) f M) := by
      rw [localWeightedPressurePremeasure_def, localWeightedPressurePremeasure_def,
        ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun c ↦ ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top]
      refine le_iInf fun hc ↦ ?_
      rw [isLocalCoverSubcover_iff] at hc
      let c' : ℕ → Option (ℕ × Set (X 0)) := fun j ↦ (c j).map fun p ↦ (M * p.1, p.2)
      have hc' : IsLocalCoverSubcover (T 0) τ a 𝒰 Z (N_idx + 1) c' := by
        rw [isLocalCoverSubcover_iff]
        refine ⟨fun j n' A hj ↦ ?_, ?_⟩
        · cases hcj : c j with
          | none => simp [c', hcj] at hj
          | some p =>
            simp only [c', hcj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl⟩ := hj
            obtain ⟨hn, hne, hm, E, hE, hAE⟩ := hc.1 j p.1 p.2 hcj
            obtain ⟨E', hE', hEE'⟩ := hfwd_cov p.1 hE
            exact ⟨hn.trans (Nat.le_mul_of_pos_left p.1 hM), hne, hm, E', hE', hAE.trans hEE'⟩
        · refine hc.2.trans (Set.iUnion_mono fun j ↦ ?_)
          cases hcj : c j <;> simp [c', hcj]
      refine (iInf₂_le_of_le c' hc' le_rfl).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      cases hcj : c j with
      | none => simp [c', hcj]
      | some p =>
        simp only [c', hcj, Option.map_some, Option.elim_some]
        exact hfwd_cost p.1 (hc.1 j p.1 p.2 hcj).2.1
    rw [hpreM0, mul_zero] at hle; exact hle

/-- **Proposition 2.6 (Power Rule for Average Local Weighted Topological Pressure)**:
for any factor tower $(X_i, T_i)_{i=0}^m$ with compact $X_0$, valid weights $\mathbf{a}$, open
covers $\mathcal{U}_i$, subset $Z \subseteq X_0$, continuous potential $f \in C(X_0, \mathbb{R})$,
and integer $M \ge 1$,
$$P_W^{\mathbf{a}}(T_1, Z, \{\mathcal{U}_i\}, f) =
  \frac{1}{M} P_W^{\mathbf{a}}(T_1^M, Z, \{(\mathcal{U}_i)_0^{M-1}\}, S_M f).$$ -/
theorem avgLocalWeightedPressure_iterate {m : ℕ} {X : Fin (m + 1) → Type*}
    [∀ i, TopologicalSpace (X i)] [CompactSpace (X 0)] [MeasurableSpace (X 0)]
    {T : ∀ i, X i → X i} {τ : ∀ i, X 0 → X i} (hTower : IsFactorTower T τ)
    {a : Fin (m + 1) → ℝ} (ha : IsValidWeights a) (𝒰 : ∀ i, Set (Set (X i)))
    (Z : Set (X 0)) {M : ℕ} (hM : 1 ≤ M) (f : C(X 0, ℝ)) :
    avgLocalWeightedPressure (T 0) τ a 𝒰 Z f =
      (((1 / (M : ℝ) : ℝ) : EReal)) *
        avgLocalWeightedPressure ((T 0)^[M]) τ a (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z
          (birkhoffSum (T 0) f M) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  rw [avgLocalWeightedPressure_def, avgLocalWeightedPressure_def]
  refine sInf_coe_zero_scale hM_pos fun s ↦ ?_
  obtain ⟨hfwd_cov, hfwd_cost, hrev⟩ := power_rule_step_bounds hTower ha 𝒰 hM f s
  constructor
  · intro hs0
    rw [avgLocalWeightedPressureMeasure_def] at hs0 ⊢
    refine nonpos_iff_eq_zero.mp (iSup_le fun M_idx ↦ ?_)
    obtain ⟨N₁, C_rev, hCrev_pos, hstep⟩ := hrev (M_idx + 1)
    have hpre0 : avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N₁ + 1) f = 0 :=
      nonpos_iff_eq_zero.mp (hs0 ▸ le_iSup (fun K ↦
        avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (K + 1) f) N₁)
    have hle : avgLocalWeightedPressurePremeasure ((T 0)^[M]) τ a
        (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (M_idx + 1)
          (birkhoffSum (T 0) f M) ≤
        ENNReal.ofReal C_rev * avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N₁ + 1) f := by
      rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
        avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
        ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hCrev_pos).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun c ↦ ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hCrev_pos).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun hc ↦ ?_
      rw [isWeightedLocalCover_iff] at hc
      let m_step (n : ℕ) : ℕ := if hn : N₁ ≤ n then (hstep n hn).choose else 0
      let c' : ℕ → Option (ℕ × Set (X 0) × ℝ) := fun j ↦
        match c j with
        | none => none
        | some (n, A, w) =>
          if N₁ ≤ n then some (m_step n, A, w) else none
      have hc' : IsWeightedLocalCover ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) (Z.indicator fun _ ↦ (1 : ℝ)) (M_idx + 1) c' := by
        rw [isWeightedLocalCover_iff]
        refine ⟨fun j n' A w hj ↦ ?_, fun x ↦ ?_⟩
        · dsimp only [c'] at hj
          cases hcj : c j with
          | none => rw [hcj] at hj; cases hj
          | some p =>
            obtain ⟨hn_s, hw, hne, hm, E, hE, hAE⟩ := hc.1 j p.1 p.2.1 p.2.2 hcj
            have hn : N₁ ≤ p.1 := Nat.le_of_succ_le hn_s
            rw [hcj] at hj; simp only [hn, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl, rfl⟩ := hj
            have hm_eq : m_step p.1 = (hstep p.1 hn).choose := by
              simp [m_step, hn]
            rw [hm_eq]
            obtain ⟨hn_t, hcov_t, _⟩ := (hstep p.1 hn).choose_spec
            obtain ⟨E', hE', hEE'⟩ := hcov_t hE
            exact ⟨hn_t, hw, hne, hm, E', hE', hAE.trans hEE'⟩
        · refine (hc.2 x).trans_eq (tsum_congr fun j ↦ ?_)
          dsimp only [c']
          cases hcj : c j with
          | none => simp
          | some p =>
            have hn : N₁ ≤ p.1 := Nat.le_of_succ_le (hc.1 j p.1 p.2.1 p.2.2 hcj).1
            simp [hn]
      refine (iInf₂_le_of_le c' hc' le_rfl).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      dsimp only [c']
      cases hcj : c j with
      | none => simp
      | some p =>
        obtain ⟨hn_s, _, hne, _, _⟩ := hc.1 j p.1 p.2.1 p.2.2 hcj
        have hn : N₁ ≤ p.1 := Nat.le_of_succ_le hn_s
        have hm_eq : m_step p.1 = (hstep p.1 hn).choose := by
          simp [m_step, hn]
        simp only [hn, ↓reduceIte, Option.elim_some, hm_eq]
        calc ENNReal.ofReal p.2.2 *
                weightedTermCost ((T 0)^[M]) (a 0) ((M : ℝ) * s) (birkhoffSum (T 0) f M) _ p.2.1
            ≤ ENNReal.ofReal p.2.2 *
                (ENNReal.ofReal C_rev * weightedTermCost (T 0) (a 0) s f p.1 p.2.1) :=
              mul_le_mul_right ((hstep p.1 hn).choose_spec.2.2 hne) _
          _ = ENNReal.ofReal C_rev *
                (ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f p.1 p.2.1) := by ac_rfl
    rw [hpre0, mul_zero] at hle; exact hle
  · intro hsM0
    rw [avgLocalWeightedPressureMeasure_def] at hsM0 ⊢
    refine nonpos_iff_eq_zero.mp (iSup_le fun N_idx ↦ ?_)
    have hpreM0 : avgLocalWeightedPressurePremeasure ((T 0)^[M]) τ a
        (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (N_idx + 1)
          (birkhoffSum (T 0) f M) = 0 :=
      nonpos_iff_eq_zero.mp (hsM0 ▸ le_iSup (fun K ↦
        avgLocalWeightedPressurePremeasure ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (K + 1)
            (birkhoffSum (T 0) f M)) N_idx)
    let C_fwd : ℝ := Real.exp (((M : ℝ) * ‖f‖) / a 0)
    have hle : avgLocalWeightedPressurePremeasure (T 0) τ a 𝒰 Z s (N_idx + 1) f ≤
        ENNReal.ofReal C_fwd * avgLocalWeightedPressurePremeasure ((T 0)^[M]) τ a
          (fun i ↦ dynSetCover (T i) (𝒰 i) M) Z ((M : ℝ) * s) (N_idx + 1)
            (birkhoffSum (T 0) f M) := by
      rw [avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
        avgLocalWeightedPressurePremeasure_def, avgLocalWeightedPressureFnPremeasure_def,
        ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top]
      refine le_iInf fun c ↦ ?_
      rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
        ENNReal.ofReal_ne_top]
      refine le_iInf fun hc ↦ ?_
      rw [isWeightedLocalCover_iff] at hc
      let c' : ℕ → Option (ℕ × Set (X 0) × ℝ) :=
        fun j ↦ (c j).map fun p ↦ (M * p.1, p.2.1, p.2.2)
      have hc' : IsWeightedLocalCover (T 0) τ a 𝒰 (Z.indicator fun _ ↦ (1 : ℝ)) (N_idx + 1) c' := by
        rw [isWeightedLocalCover_iff]
        refine ⟨fun j n' A w hj ↦ ?_, fun x ↦ ?_⟩
        · cases hcj : c j with
          | none => simp [c', hcj] at hj
          | some p =>
            simp only [c', hcj, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
            obtain ⟨rfl, rfl, rfl⟩ := hj
            obtain ⟨hn, hw, hne, hm, E, hE, hAE⟩ := hc.1 j p.1 p.2.1 p.2.2 hcj
            obtain ⟨E', hE', hEE'⟩ := hfwd_cov p.1 hE
            exact ⟨hn.trans (Nat.le_mul_of_pos_left p.1 hM), hw, hne, hm, E', hE', hAE.trans hEE'⟩
        · refine (hc.2 x).trans_eq (tsum_congr fun j ↦ ?_)
          cases hcj : c j <;> simp [c', hcj]
      refine (iInf₂_le_of_le c' hc' le_rfl).trans ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      cases hcj : c j with
      | none => simp [c', hcj]
      | some p =>
        simp only [c', hcj, Option.map_some, Option.elim_some]
        calc ENNReal.ofReal p.2.2 * weightedTermCost (T 0) (a 0) s f (M * p.1) p.2.1
            ≤ ENNReal.ofReal p.2.2 * (ENNReal.ofReal C_fwd *
                weightedTermCost ((T 0)^[M]) (a 0) ((M : ℝ) * s)
                  (birkhoffSum (T 0) f M) p.1 p.2.1) :=
              mul_le_mul_right (hfwd_cost p.1 (hc.1 j p.1 p.2.1 p.2.2 hcj).2.2.1) _
          _ = ENNReal.ofReal C_fwd * (ENNReal.ofReal p.2.2 *
                weightedTermCost ((T 0)^[M]) (a 0) ((M : ℝ) * s)
                  (birkhoffSum (T 0) f M) p.1 p.2.1) := by ac_rfl
    rw [hpreM0, mul_zero] at hle; exact hle

end Papers.arxiv_2307_08021
