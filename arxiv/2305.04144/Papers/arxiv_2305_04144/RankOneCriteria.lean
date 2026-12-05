module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by linear integral operators with separable kernels in $L_p$", arXiv:2305.04144,
   https://arxiv.org/abs/2305.04144. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04144.GeneralCriteria

/-!
# Rank-One Separable Kernel Criteria (Corollary 5)

This module formalizes Corollary 5 (`\label{CorIntOpGenSepKernelsOnlyOneTerm}`) from Section 3
(`\label{SecRepreBothLI}`) of Djinja, Silvestrov, and Tumwesigye (`arXiv:2305.04144v1`) under
standard Lean axioms, characterizing $A B = B F(A)$ for rank-one separable integral operators in
terms of supports and proportionality constants.

## Main declarations

* `Papers.«arxiv-2305.04144».corIntOpGenSepKernelsOnlyOneTerm_aeval`: rank-one criterion for
  arbitrary `F : ℝ[X]`.
* `Papers.«arxiv-2305.04144».corIntOpGenSepKernelsOnlyOneTerm`: rank-one criterion for
  `F(z) = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j)`.

## Source correspondence

* Section 3 (`\label{CorIntOpGenSepKernelsOnlyOneTerm}`):
  `corIntOpGenSepKernelsOnlyOneTerm_aeval`, `corIntOpGenSepKernelsOnlyOneTerm`.

## Formalization notes

Corollary 5 is generalized to omit the unnecessary hypothesis $A \neq 0$, requiring only
$B \neq 0$.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Polynomial

namespace Papers.arxiv_2305_04144

section OneTermCorollary

private theorem ae_prod_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {P : X → Prop} (h : ∀ᵐ x ∂μ, P x) :
    ∀ᵐ p : X × Y ∂(μ.prod ν), P p.1 :=
  Measure.quasiMeasurePreserving_fst.ae h

private theorem ae_prod_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {Q : Y → Prop} (h : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ p : X × Y ∂(μ.prod ν), Q p.2 :=
  Measure.quasiMeasurePreserving_snd.ae h

private theorem ae_prod_mul_eq_zero_iff {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [SigmaFinite μ] [SigmaFinite ν]
    {u v : X → ℝ} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v ν) :
    (∀ᵐ p : X × X ∂(μ.prod ν), u p.1 * v p.2 = 0) ↔ (u =ᵐ[μ] 0) ∨ (v =ᵐ[ν] 0) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · by_contra! hne
    have h1 := (ae_eq_prod_iff_ae_ae (F₁ := fun t s ↦ u t * v s) (F₂ := fun _ _ ↦ (0 : ℝ))
      (by
        have h1' : AEStronglyMeasurable (fun p : X × X ↦ u p.1) (μ.prod ν) :=
          hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
        have h2' : AEStronglyMeasurable (fun p : X × X ↦ v p.2) (μ.prod ν) :=
          hv.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact (h1'.mul h2').congr (Filter.Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p))
      aestronglyMeasurable_const).mp h
    have h2 : ¬ ∀ x, (∀ᵐ y ∂ν, u x * v y = 0) → u x = 0 := fun hall ↦ hne.1 (h1.mono hall)
    push Not at h2
    obtain ⟨x₀, hx₀_ae, hx₀_ne⟩ := h2
    exact hne.2 (hx₀_ae.mono fun y hy ↦ (mul_eq_zero.mp hy).resolve_left hx₀_ne)
  · rintro (hu0 | hv0)
    · exact (ae_prod_fst hu0).mono fun p hp ↦ by simp [hp]
    · exact (ae_prod_snd hv0).mono fun p hp ↦ by simp [hp]

private theorem rankOne_sepIntOp_ne_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {G : Set X} {b e : X → ℝ} (hb : MemLp b p μ) (he : MemLp e q (μ.restrict G))
    (hB : sepIntOp G (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) ≠ 0) :
    ¬ (b =ᵐ[μ] 0) ∧ ¬ (e =ᵐ[μ.restrict G] 0) := by
  refine ⟨fun hb0 ↦ hB ?_, fun he0 ↦ hB ?_⟩
  · ext u
    filter_upwards [coeFn_sepIntOp_sum G (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) u,
      hb0, Lp.coeFn_zero ℝ p μ] with t ht hbt hz
    simp only [Pi.zero_apply] at hbt hz
    rw [ht, zero_apply, hz, Fintype.sum_unique, hbt, zero_mul]
  · ext u
    filter_upwards [coeFn_sepIntOp_sum G (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) u,
      Lp.coeFn_zero ℝ p μ] with t ht hz
    simp only [Pi.zero_apply] at hz
    rw [ht, zero_apply, hz, Fintype.sum_unique, pairingQ_congr_ae_left μ G he0,
      pairingQ_zero_left, mul_zero]

private theorem rankOne_support_prod_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {S₁ S₂ : Set X} {a b c e : X → ℝ}
    (ha : AEStronglyMeasurable a (μ.restrict S₁)) (hb : AEStronglyMeasurable b (μ.restrict S₁))
    (hc : AEStronglyMeasurable c (μ.restrict S₂)) (he : AEStronglyMeasurable e (μ.restrict S₂))
    (hb_supp : ∀ᵐ t ∂(μ.restrict S₁), b t ≠ 0) (he_supp : ∀ᵐ s ∂(μ.restrict S₂), e s ≠ 0)
    (δ₀ k₁ k₂ : ℝ) (hk₂ : k₂ ≠ 0) :
    (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
      ∃ lam : ℝ, ∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
        c p.2 * k₁ = lam * e p.2 ∧ a p.1 = ((δ₀ + lam) / k₂) * b p.1 := by
  refine ⟨fun hprod ↦ ?_, fun ⟨lam, hlam⟩ ↦ hlam.mono fun p ⟨hc_eq, ha_eq⟩ ↦ ?_⟩
  · set ν₁ := μ.restrict S₁; set ν₂ := μ.restrict S₂
    by_cases hν₁ : ν₁ Set.univ = 0
    · exact ⟨0, by simp [Measure.measure_univ_eq_zero.mp hν₁, Filter.Eventually]⟩
    · by_cases hν₂ : ν₂ Set.univ = 0
      · exact ⟨0, by simp [Measure.measure_univ_eq_zero.mp hν₂, Filter.Eventually]⟩
      · have : NeZero ν₁ := ⟨Measure.measure_univ_eq_zero.not.mp hν₁⟩
        have : NeZero ν₂ := ⟨Measure.measure_univ_eq_zero.not.mp hν₂⟩
        have hL_meas : AEStronglyMeasurable
            (fun p : X × X ↦ (k₂ * a p.1 - δ₀ * b p.1) * e p.2) (ν₁.prod ν₂) := by
          have h1 : AEStronglyMeasurable (fun p : X × X ↦ k₂ * a p.1 - δ₀ * b p.1) (ν₁.prod ν₂) :=
            ((ha.const_mul k₂).sub (hb.const_mul δ₀)).comp_quasiMeasurePreserving
              Measure.quasiMeasurePreserving_fst
          have h2 : AEStronglyMeasurable (fun p : X × X ↦ e p.2) (ν₁.prod ν₂) :=
            he.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          exact (h1.mul h2).congr (Filter.Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p)
        have hR_meas : AEStronglyMeasurable
            (fun p : X × X ↦ k₁ * b p.1 * c p.2) (ν₁.prod ν₂) := by
          have h1 : AEStronglyMeasurable (fun p : X × X ↦ k₁ * b p.1) (ν₁.prod ν₂) :=
            (hb.const_mul k₁).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
          have h2 : AEStronglyMeasurable (fun p : X × X ↦ c p.2) (ν₁.prod ν₂) :=
            hc.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          exact (h1.mul h2).congr (Filter.Eventually.of_forall fun p ↦ Pi.mul_apply _ _ p)
        have hslice1 := (ae_eq_prod_iff_ae_ae
          (F₁ := fun t s ↦ (k₂ * a t - δ₀ * b t) * e s)
          (F₂ := fun t s ↦ k₁ * b t * c s) hL_meas hR_meas).mp hprod
        obtain ⟨t₀, ht₀_ae, ht₀_ne⟩ := (hslice1.and hb_supp).exists
        set lam : ℝ := k₂ * (a t₀ / b t₀) - δ₀
        have hc_ae : ∀ᵐ s ∂ν₂, c s * k₁ = lam * e s := ht₀_ae.mono fun s hs ↦ by
          dsimp only [lam]; field_simp [ht₀_ne]; linear_combination -hs
        have hqmp21 : QuasiMeasurePreserving Prod.swap (ν₂.prod ν₁) (ν₁.prod ν₂) :=
          ⟨measurable_swap.aemeasurable, by rw [Measure.prod_swap]⟩
        have hL_swap : AEStronglyMeasurable
            (fun p : X × X ↦ (k₂ * a p.2 - δ₀ * b p.2) * e p.1) (ν₂.prod ν₁) :=
          hL_meas.comp_quasiMeasurePreserving hqmp21
        have hR_swap : AEStronglyMeasurable
            (fun p : X × X ↦ k₁ * b p.2 * c p.1) (ν₂.prod ν₁) :=
          hR_meas.comp_quasiMeasurePreserving hqmp21
        have hprod_swap : ∀ᵐ p : X × X ∂(ν₂.prod ν₁),
            (k₂ * a p.2 - δ₀ * b p.2) * e p.1 = k₁ * b p.2 * c p.1 :=
          hqmp21.ae hprod
        have hslice2 := (ae_eq_prod_iff_ae_ae
          (F₁ := fun s t ↦ (k₂ * a t - δ₀ * b t) * e s)
          (F₂ := fun s t ↦ k₁ * b t * c s) hL_swap hR_swap).mp hprod_swap
        obtain ⟨s₀, hs₀_ae, hs₀_ne, hs₀_eq⟩ := (hslice2.and (he_supp.and hc_ae)).exists
        have ha_ae : ∀ᵐ t ∂ν₁, a t = ((δ₀ + lam) / k₂) * b t := hs₀_ae.mono fun t ht ↦ by
          have hsub : k₂ * a t - δ₀ * b t = lam * b t := mul_right_cancel₀ hs₀_ne (by
            calc (k₂ * a t - δ₀ * b t) * e s₀ = k₁ * b t * c s₀ := ht
              _ = b t * (c s₀ * k₁) := by ring
              _ = (lam * b t) * e s₀ := by rw [hs₀_eq]; ring)
          field_simp [hk₂]; linarith
        exact ⟨lam, (ae_prod_snd hc_ae).and (ae_prod_fst ha_ae)⟩
  · rw [ha_eq]
    have h1 : k₂ * (((δ₀ + lam) / k₂) * b p.1) - δ₀ * b p.1 = lam * b p.1 := by
      field_simp [hk₂]; ring
    rw [h1, mul_assoc, mul_comm (b p.1) (e p.2), ← mul_assoc, ← hc_eq]; ring

private theorem ae_mul_const_eq_zero_iff {X : Type*} [MeasurableSpace X] (ν : Measure X)
    (k : ℝ) (f : X → ℝ) :
    (∀ᵐ x ∂ν, k * f x = 0) ↔ k = 0 ∨ (∀ᵐ x ∂ν, f x = 0) := by
  by_cases hk : k = 0 <;> simp [hk]

private theorem rankOne_prod_split_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {G S₁ S₂ : Set X} (hG : MeasurableSet G) (hS₁ : MeasurableSet S₁)
    (hS₂ : MeasurableSet S₂) (hS₂G : S₂ ⊆ G) (Q : X × X → Prop)
    (hQ : ∀ᵐ p : X × X ∂(μ.prod μ), p.1 ∉ S₁ → p.2 ∈ G → p.2 ∉ S₂ → Q p) :
    (∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)), Q p) ↔
      (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)), Q p) ∧
      (∀ᵐ p : X × X ∂((μ.restrict S₁ᶜ).prod (μ.restrict G)), Q p) ∧
      (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict (G \ S₂))), Q p) := by
  have h1 : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)), Q p) ↔
      ∀ᵐ p : X × X ∂(μ.prod μ), p.2 ∈ G → Q p := by
    have hm : μ.prod (μ.restrict G) = (μ.prod μ).restrict (Set.univ ×ˢ G) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hm, ae_restrict_iff' (MeasurableSet.univ.prod hG)]; simp
  have h2 : ∀ {A₁ A₂ : Set X}, MeasurableSet A₁ → MeasurableSet A₂ →
      ((∀ᵐ p : X × X ∂((μ.restrict A₁).prod (μ.restrict A₂)), Q p) ↔
        ∀ᵐ p : X × X ∂(μ.prod μ), p.1 ∈ A₁ → p.2 ∈ A₂ → Q p) := fun {A₁ A₂} hA₁ hA₂ ↦ by
    rw [Measure.prod_restrict, ae_restrict_iff' (hA₁.prod hA₂)]; simp
  rw [h1, h2 hS₁ hS₂, h2 hS₁.compl hG, h2 hS₁ (hG.diff hS₂)]
  refine ⟨fun h ↦ ⟨h.mono fun p hp _ hs2 ↦ hp (hS₂G hs2),
    h.mono fun p hp _ hg ↦ hp hg, h.mono fun p hp _ hg ↦ hp hg.1⟩,
    fun ⟨ha1, ha2, ha3⟩ ↦ ?_⟩
  filter_upwards [ha1, ha2, ha3, hQ] with p hp1 hp2 hp3 _ hpG
  by_cases hs1 : p.1 ∈ S₁
  · by_cases hs2 : p.2 ∈ S₂ <;> [exact hp1 hs1 hs2; exact hp3 hs1 ⟨hpG, hs2⟩]
  · exact hp2 hs1 hpG

private theorem rankOne_prod_kernel_iff {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {a b c e : X → ℝ}
    (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hc : AEStronglyMeasurable c (μ.restrict G_A)) (he : AEStronglyMeasurable e (μ.restrict G_B))
    (hb_ne0 : ¬ (b =ᵐ[μ] 0)) (he_ne0 : ¬ (e =ᵐ[μ.restrict G_B] 0))
    (δ₀ k₁ k₂ : ℝ) :
    let G := G_A ∩ G_B
    ((∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ G))), b p.1 * (k₁ * c p.2) = 0) ∧
      (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ G))),
        (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = 0)) ↔
      ((k₂ ≠ 0 → ∃ lam : ℝ,
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            c p.2 * k₁ = lam * e p.2 ∧ a p.1 = ((δ₀ + lam) / k₂) * b p.1) ∧
        (k₂ = 0 →
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            k₁ * c p.2 = -δ₀ * e p.2)) ∧
      (k₂ = 0 ∨ ∀ᵐ t ∂(μ.restrict (Function.support b)ᶜ), a t = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G \ Function.support e)), c s = 0) ∧
      ((∀ᵐ t ∂μ, k₂ * a t - δ₀ * b t = 0) ∨
        ∀ᵐ s ∂(μ.restrict (G_B \ G)), e s = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G_A \ G)), c s = 0) := by
  intro G
  set S₁ : Set X := Function.support (hb.mk b)
  set S₂ : Set X := Function.support (he.mk e) ∩ G
  have hG_meas : MeasurableSet G := hGA.inter hGB
  have hS₁ : MeasurableSet S₁ := hb.measurable_mk (measurableSet_singleton 0).compl
  have hS₂ : MeasurableSet S₂ := (he.measurable_mk (measurableSet_singleton 0).compl).inter hG_meas
  have he_mk_G : e =ᵐ[μ.restrict G] he.mk e :=
    ae_restrict_of_ae_restrict_of_subset (Set.inter_subset_right : G ⊆ G_B) he.ae_eq_mk
  have he_G_iff : ∀ᵐ x ∂μ, x ∈ G → (e x ≠ 0 ↔ he.mk e x ≠ 0) :=
    (ae_restrict_iff' hG_meas).mp (he_mk_G.mono fun x hx ↦ by rw [hx])
  have hset1 : μ.restrict (Function.support b) = μ.restrict S₁ :=
    Measure.restrict_congr_set (hb.ae_eq_mk.mono fun x hx ↦ by
      change b x ≠ 0 ↔ hb.mk b x ≠ 0; rw [hx])
  have hset1c : μ.restrict (Function.support b)ᶜ = μ.restrict S₁ᶜ :=
    Measure.restrict_congr_set (hb.ae_eq_mk.mono fun x hx ↦ by
      change ¬ (b x ≠ 0) ↔ ¬ (hb.mk b x ≠ 0); rw [hx])
  have hset2 : μ.restrict (Function.support e ∩ G) = μ.restrict S₂ :=
    Measure.restrict_congr_set (he_G_iff.mono fun x hx ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨(hx h2).mp h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨(hx h2).mpr h1, h2⟩⟩)
  have hset2d : μ.restrict (G \ Function.support e) = μ.restrict (G \ S₂) :=
    Measure.restrict_congr_set (he_G_iff.mono fun x hx ↦
      ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun ⟨h3, _⟩ ↦ h2 ((hx h1).mpr h3)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨h1, fun h3 ↦ h2 ⟨(hx h1).mp h3, h1⟩⟩⟩)
  rw [hset1, hset1c, hset2, hset2d]
  have hb_on_S₁ : ∀ᵐ t ∂(μ.restrict S₁), b t ≠ 0 :=
    (ae_restrict_iff' hS₁).mpr (hb.ae_eq_mk.mono fun t ht htS₁ h0 ↦ htS₁ (ht.symm.trans h0))
  have hb_on_S₁c : ∀ᵐ t ∂(μ.restrict S₁ᶜ), b t = 0 :=
    (ae_restrict_iff' hS₁.compl).mpr (hb.ae_eq_mk.mono fun t ht htS₁c ↦
      by_contra fun hne ↦ htS₁c fun h0 ↦ hne (ht.trans h0))
  have he_on_S₂ : ∀ᵐ s ∂(μ.restrict S₂), e s ≠ 0 :=
    (ae_restrict_iff' hS₂).mpr (((ae_restrict_iff' hG_meas).mp he_mk_G).mono
      fun s hs ⟨h1, h2⟩ h0 ↦ h1 ((hs h2).symm.trans h0))
  have he_on_Gdiff : ∀ᵐ s ∂(μ.restrict (G \ S₂)), e s = 0 :=
    (ae_restrict_iff' (hG_meas.diff hS₂)).mpr (((ae_restrict_iff' hG_meas).mp he_mk_G).mono
      fun s hs ⟨h1, h2⟩ ↦ by_contra fun hne ↦ h2 ⟨fun h0 ↦ hne ((hs h1).trans h0), h1⟩)
  have hbS₁_ne0 : ¬ (b =ᵐ[μ.restrict S₁] 0) := fun hbS₁0 ↦ hb_ne0 (by
    filter_upwards [(ae_restrict_iff' hS₁).mp hbS₁0, (ae_restrict_iff' hS₁.compl).mp hb_on_S₁c]
      with t h1 h2
    by_cases ht : t ∈ S₁ <;> [exact h1 ht; exact h2 ht])
  have hc2_eq : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ G))), b p.1 * (k₁ * c p.2) = 0) ↔
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G_A \ G)), c s = 0) := by
    rw [ae_prod_mul_eq_zero_iff hb
      ((hc.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).const_mul k₁)]
    simp only [hb_ne0, false_or]
    exact ae_mul_const_eq_zero_iff _ k₁ c
  have hc3_eq : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ G))),
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = 0) ↔
      ((∀ᵐ t ∂μ, k₂ * a t - δ₀ * b t = 0) ∨ ∀ᵐ s ∂(μ.restrict (G_B \ G)), e s = 0) :=
    ae_prod_mul_eq_zero_iff ((ha.const_mul k₂).sub (hb.const_mul δ₀))
      (he.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl))
  rw [hc2_eq, hc3_eq]
  have ha1 := ha.mono_measure (Measure.restrict_le_self (s := S₁))
  have hb1 := hb.mono_measure (Measure.restrict_le_self (s := S₁))
  have hcG := hc.mono_measure (Measure.restrict_mono (Set.inter_subset_left : G ⊆ G_A) le_rfl)
  have heG := he.mono_measure (Measure.restrict_mono (Set.inter_subset_right : G ⊆ G_B) le_rfl)
  have hc2 := hcG.mono_measure (Measure.restrict_mono (Set.inter_subset_right : S₂ ⊆ G) le_rfl)
  have he2 := heG.mono_measure (Measure.restrict_mono (Set.inter_subset_right : S₂ ⊆ G) le_rfl)
  have hnull : ∀ᵐ p : X × X ∂(μ.prod μ), p.1 ∉ S₁ → p.2 ∈ G → p.2 ∉ S₂ →
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2 := by
    filter_upwards [ae_prod_fst ((ae_restrict_iff' hS₁.compl).mp hb_on_S₁c),
      ae_prod_snd ((ae_restrict_iff' (hG_meas.diff hS₂)).mp he_on_Gdiff)]
      with p hp1 hp2 hnot1 hG2 hnot2
    rw [hp1 hnot1, hp2 ⟨hG2, hnot2⟩]; ring
  rw [rankOne_prod_split_iff hG_meas hS₁ hS₂ (Set.inter_subset_right : S₂ ⊆ G) _ hnull]
  have h1a_eq : (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
      ((k₂ ≠ 0 → ∃ lam : ℝ,
          ∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
            c p.2 * k₁ = lam * e p.2 ∧ a p.1 = ((δ₀ + lam) / k₂) * b p.1) ∧
        (k₂ = 0 →
          ∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
            k₁ * c p.2 = -δ₀ * e p.2)) := by
    by_cases hk₂ : k₂ = 0
    · simp only [hk₂, ne_eq, not_true_eq_false, IsEmpty.forall_iff, true_implies, true_and,
        zero_mul, zero_sub]
      have hrew : (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
          -(δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
          ∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict S₂)),
            b p.1 * (k₁ * c p.2 + δ₀ * e p.2) = 0 :=
        Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
          constructor <;> intro h <;> linear_combination -h)
      have hmeas2 : AEStronglyMeasurable (fun s ↦ k₁ * c s + δ₀ * e s) (μ.restrict S₂) :=
        (hc2.const_mul k₁).add (he2.const_mul δ₀)
      rw [hrew, ae_prod_mul_eq_zero_iff hb1 hmeas2]
      simp only [hbS₁_ne0, false_or]
      have : NeZero (μ.restrict S₁) := ⟨fun h0 ↦ hbS₁_ne0 (by simp [h0, Filter.EventuallyEq])⟩
      refine ⟨fun h ↦ (ae_prod_snd h).mono fun p hp ↦ by simp only [Pi.zero_apply] at hp; linarith,
        fun h ↦ ?_⟩
      have hmeas_sum : AEStronglyMeasurable
          (fun p : X × X ↦ k₁ * c p.2 + δ₀ * e p.2) ((μ.restrict S₁).prod (μ.restrict S₂)) :=
        hmeas2.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact ((ae_eq_prod_iff_ae_ae (F₁ := fun _ s ↦ k₁ * c s + δ₀ * e s)
        (F₂ := fun _ _ ↦ (0 : ℝ)) hmeas_sum aestronglyMeasurable_const).mp
        (h.mono fun p hp ↦ by change k₁ * c p.2 + δ₀ * e p.2 = 0; linarith))
        |>.exists.elim fun _ ht ↦ ht
    · simp only [hk₂, ne_eq, not_false_eq_true, forall_true_left, IsEmpty.forall_iff, and_true]
      exact rankOne_support_prod_iff ha1 hb1 hc2 he2 hb_on_S₁ he_on_S₂ δ₀ k₁ k₂ hk₂
  have h1c_eq : (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict (G \ S₂))),
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G \ S₂)), c s = 0) := by
    have hrew : (∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict (G \ S₂))),
        (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
        ∀ᵐ p : X × X ∂((μ.restrict S₁).prod (μ.restrict (G \ S₂))),
          b p.1 * (k₁ * c p.2) = 0 :=
      Filter.eventually_congr ((ae_prod_snd he_on_Gdiff).mono fun p hp ↦ by
        rw [hp, mul_zero]; constructor <;> intro h <;> linear_combination -h)
    rw [hrew, ae_prod_mul_eq_zero_iff hb1
      ((hcG.mono_measure (Measure.restrict_mono Set.sdiff_subset le_rfl)).const_mul k₁)]
    simp only [hbS₁_ne0, false_or]
    exact ae_mul_const_eq_zero_iff _ k₁ c
  have h1b_aux : (∀ᵐ p : X × X ∂((μ.restrict S₁ᶜ).prod (μ.restrict G)),
      (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
      (k₂ = 0 ∨ (∀ᵐ t ∂(μ.restrict S₁ᶜ), a t = 0) ∨ (e =ᵐ[μ.restrict G] 0)) := by
    have hrew : (∀ᵐ p : X × X ∂((μ.restrict S₁ᶜ).prod (μ.restrict G)),
        (k₂ * a p.1 - δ₀ * b p.1) * e p.2 = k₁ * b p.1 * c p.2) ↔
        ∀ᵐ p : X × X ∂((μ.restrict S₁ᶜ).prod (μ.restrict G)), (k₂ * a p.1) * e p.2 = 0 :=
      Filter.eventually_congr ((ae_prod_fst hb_on_S₁c).mono fun p hp ↦ by
        rw [hp, mul_zero, sub_zero, mul_zero, zero_mul])
    rw [hrew, ae_prod_mul_eq_zero_iff
      ((ha.mono_measure Measure.restrict_le_self).const_mul k₂) heG]
    change (∀ᵐ t ∂(μ.restrict S₁ᶜ), k₂ * a t = 0) ∨ e =ᵐ[μ.restrict G] 0 ↔ _
    rw [ae_mul_const_eq_zero_iff, or_assoc]
  rw [h1a_eq, h1b_aux, h1c_eq]
  refine ⟨fun ⟨⟨h1a, h1b, h1c⟩, h2, h3⟩ ↦ ⟨h1a, ?_, h1c, h3, h2⟩,
    fun ⟨h1a, h1b, h1c, h3, h2⟩ ↦ ⟨⟨h1a, h1b.imp_right Or.inl, h1c⟩, h2, h3⟩⟩
  rcases h1b with hk₂0 | ha0 | heG0
  · exact Or.inl hk₂0
  · exact Or.inr ha0
  · rcases h3 with hlin | heDiff0
    · refine (ae_mul_const_eq_zero_iff (μ.restrict S₁ᶜ) k₂ a).mp ?_
      filter_upwards [ae_restrict_of_ae hlin, hb_on_S₁c] with t ht1 ht2
      rw [ht2, mul_zero, sub_zero] at ht1; exact ht1
    · exfalso; apply he_ne0
      change ∀ᵐ s ∂(μ.restrict G_B), e s = 0
      rw [ae_restrict_iff' hGB]
      filter_upwards [(ae_restrict_iff' hG_meas).mp heG0,
        (ae_restrict_iff' (hGB.diff hG_meas)).mp heDiff0] with s hs1 hs2 hsB
      by_cases hsG : s ∈ G <;> [exact hs1 hsG; exact hs2 ⟨hsB, hsG⟩]

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for rank-1 separable integral
operators and an arbitrary polynomial `F : ℝ[X]` (assuming `B ≠ 0`). -/
theorem corIntOpGenSepKernelsOnlyOneTerm_aeval {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {a b : X → ℝ} (ha : MemLp a p μ) (hb : MemLp b p μ)
    {c e : X → ℝ} (hc : MemLp c q (μ.restrict G_A)) (he : MemLp e q (μ.restrict G_B))
    (F : ℝ[X])
    (hB : sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) ≠ 0) :
    let G := G_A ∩ G_B
    let k₁ := ∑ j ∈ Finset.range F.natDegree,
      F.coeff (j + 1) * (pairingQ μ G_A a c) ^ j * pairingQ μ G_B a e
    let k₂ := pairingQ μ G_A b c
    (sepIntOp G_A (fun _ : Unit ↦ ha) (fun _ : Unit ↦ hc) ∘L
        sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) =
      sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) ∘L
        Polynomial.aeval (sepIntOp G_A (fun _ : Unit ↦ ha) (fun _ : Unit ↦ hc)) F) ↔
      ((k₂ ≠ 0 → ∃ lam : ℝ,
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            c p.2 * k₁ = lam * e p.2 ∧ a p.1 = ((F.coeff 0 + lam) / k₂) * b p.1) ∧
        (k₂ = 0 →
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            k₁ * c p.2 = -F.coeff 0 * e p.2)) ∧
      (k₂ = 0 ∨ ∀ᵐ t ∂(μ.restrict (Function.support b)ᶜ), a t = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G \ Function.support e)), c s = 0) ∧
      ((∀ᵐ t ∂μ, k₂ * a t - F.coeff 0 * b t = 0) ∨
        ∀ᵐ s ∂(μ.restrict (G_B \ G)), e s = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G_A \ G)), c s = 0) := by
  intro G k₁ k₂
  obtain ⟨hb_ne0, he_ne0⟩ := rankOne_sepIntOp_ne_zero hb he hB
  have hiter : ∀ j : ℕ, ∀ idx : Fin (j + 1) → Unit,
      iterGamma μ G_A (fun _ : Unit ↦ a) (fun _ : Unit ↦ c) j idx = (pairingQ μ G_A a c) ^ j :=
    fun j _ ↦ by rw [iterGamma_eq_prod]; simp
  have hk₁_mul : ∀ x y : ℝ, (∑ j ∈ Finset.range F.natDegree,
      F.coeff (j + 1) * x * pairingQ μ G_B a e * (pairingQ μ G_A a c) ^ j * y) =
      k₁ * x * y := fun x y ↦ by
    dsimp only [k₁]; simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [thmBothIntOPGenSeptedKernels_aeval hGA hGB
    (fun _ : Unit ↦ ha) (fun _ : Unit ↦ hc) (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) F]
  have hc1 : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
      -(∑ _ : Unit, F.coeff 0 * b p.1 * e p.2) +
        (∑ _ : Unit, ∑ _ : Unit, a p.1 * pairingQ μ G_A b c * e p.2) =
      ∑ _ : Unit, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → Unit,
        F.coeff (j + 1) * b p.1 * pairingQ μ G_B e a *
          iterGamma μ G_A (fun _ : Unit ↦ a) (fun _ : Unit ↦ c) j idx * c p.2) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)),
        (k₂ * a p.1 - F.coeff 0 * b p.1) * e p.2 = k₁ * b p.1 * c p.2 :=
    Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
      simp_rw [Fintype.sum_unique, hiter, pairingQ_comm μ G_B e a, hk₁_mul]
      constructor <;> intro h <;> linarith)
  have hc2 : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ G))),
      (∑ _ : Unit, ∑ j ∈ Finset.range F.natDegree, ∑ idx : Fin (j + 1) → Unit,
        F.coeff (j + 1) * b p.1 * pairingQ μ G_B e a *
          iterGamma μ G_A (fun _ : Unit ↦ a) (fun _ : Unit ↦ c) j idx * c p.2) = 0) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ G))), b p.1 * (k₁ * c p.2) = 0 :=
    Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
      simp_rw [Fintype.sum_unique, hiter, pairingQ_comm μ G_B e a, hk₁_mul]
      constructor <;> intro h <;> linear_combination h)
  have hc3 : (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ G))),
      (∑ _ : Unit, F.coeff 0 * b p.1 * e p.2) =
        (∑ _ : Unit, ∑ _ : Unit, pairingQ μ G_A b c * a p.1 * e p.2)) ↔
      ∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ G))),
        (k₂ * a p.1 - F.coeff 0 * b p.1) * e p.2 = 0 :=
    Filter.eventually_congr (Filter.Eventually.of_forall fun p ↦ by
      simp only [Fintype.sum_unique]
      change F.coeff 0 * b p.1 * e p.2 = k₂ * a p.1 * e p.2 ↔ _
      constructor <;> intro h <;> linear_combination -h)
  change ((∀ᵐ p : X × X ∂(μ.prod (μ.restrict G)), _) ∧
    (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_A \ G))), _) ∧
    (∀ᵐ p : X × X ∂(μ.prod (μ.restrict (G_B \ G))), _)) ↔ _
  rw [hc1, hc2, hc3]
  exact rankOne_prod_kernel_iff hGA hGB ha.aestronglyMeasurable hb.aestronglyMeasurable
    hc.aestronglyMeasurable he.aestronglyMeasurable hb_ne0 he_ne0 (F.coeff 0) k₁ k₂

/-- Characterization of `A ∘L B = B ∘L Polynomial.aeval A F` for rank-1 separable integral
operators and `F(z) = ∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j)` (assuming
`B ≠ 0`). -/
theorem corIntOpGenSepKernelsOnlyOneTerm {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [ENNReal.HolderConjugate p q]
    {G_A G_B : Set X} (hGA : MeasurableSet G_A) (hGB : MeasurableSet G_B)
    {a b : X → ℝ} (ha : MemLp a p μ) (hb : MemLp b p μ)
    {c e : X → ℝ} (hc : MemLp c q (μ.restrict G_A)) (he : MemLp e q (μ.restrict G_B))
    (n : ℕ) (δ : ℕ → ℝ)
    (hB : sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) ≠ 0) :
    let G := G_A ∩ G_B
    let k₁ := ∑ j ∈ Finset.range n,
      δ (j + 1) * (pairingQ μ G_A a c) ^ j * pairingQ μ G_B a e
    let k₂ := pairingQ μ G_A b c
    (sepIntOp G_A (fun _ : Unit ↦ ha) (fun _ : Unit ↦ hc) ∘L
        sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) =
      sepIntOp G_B (fun _ : Unit ↦ hb) (fun _ : Unit ↦ he) ∘L
        Polynomial.aeval (sepIntOp G_A (fun _ : Unit ↦ ha) (fun _ : Unit ↦ hc))
          (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j))) ↔
      ((k₂ ≠ 0 → ∃ lam : ℝ,
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            c p.2 * k₁ = lam * e p.2 ∧ a p.1 = ((δ 0 + lam) / k₂) * b p.1) ∧
        (k₂ = 0 →
          ∀ᵐ p : X × X ∂((μ.restrict (Function.support b)).prod
            (μ.restrict (Function.support e ∩ G))),
            k₁ * c p.2 = -δ 0 * e p.2)) ∧
      (k₂ = 0 ∨ ∀ᵐ t ∂(μ.restrict (Function.support b)ᶜ), a t = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G \ Function.support e)), c s = 0) ∧
      ((∀ᵐ t ∂μ, k₂ * a t - δ 0 * b t = 0) ∨
        ∀ᵐ s ∂(μ.restrict (G_B \ G)), e s = 0) ∧
      (k₁ = 0 ∨ ∀ᵐ s ∂(μ.restrict (G_A \ G)), c s = 0) := by
  intro G k₁ k₂
  have hk₁_eq : (∑ j ∈ Finset.range
      (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).natDegree,
      (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff (j + 1) *
        pairingQ μ G_B a e * (pairingQ μ G_A a c) ^ j) = k₁ := by
    dsimp only [k₁]; simp_rw [mul_assoc]
    rw [sum_range_natDegree_poly_eq n δ (fun j ↦ pairingQ μ G_B a e * (pairingQ μ G_A a c) ^ j)]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h := corIntOpGenSepKernelsOnlyOneTerm_aeval hGA hGB ha hb hc he
    (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)) hB
  dsimp only at h
  have hk₁_eq' : (∑ j ∈ Finset.range
      (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).natDegree,
      (∑ m ∈ Finset.range (n + 1), Polynomial.monomial m (δ m)).coeff (j + 1) *
        pairingQ μ G_A a c ^ j * pairingQ μ G_B a e) = k₁ := by
    rw [← hk₁_eq]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rwa [hk₁_eq', coeff_zero_sum_monomial] at h

end OneTermCorollary

end Papers.arxiv_2305_04144
