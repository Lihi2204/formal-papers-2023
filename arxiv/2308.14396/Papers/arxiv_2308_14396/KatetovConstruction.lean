module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafa{\l} Filip\'ow, Krzysztof Kowitz, Adam
   Kwela, Jacek Tryba, "New Hindman spaces", arXiv:2308.14396 (v1),
   https://arxiv.org/abs/2308.14396 (DOI: https://doi.org/10.1090/proc/15720). Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.MartinsAxiom
public import Papers.arxiv_2308_14396.HindmanSpaces

import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Pairing

/-!
# Katětov Order Characterization and CH Construction of Hindman Non-$\mathcal{I}$-Spaces

Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), this module proves that for every
free ideal $\mathcal{I}$ on $\mathbb{N}$ satisfying $\mathcal{I} \not\le_K \mathcal{H}$ in the
Katětov preorder (`¬ IsKatetovLE I hindmanIdeal`), there exists a $T_1$ separable
Hindman topological space $X$ that is not an $\mathcal{I}$-space and has both unique sequential
limits and unique IP-limits. Combining this transfinite construction with the $F_\sigma$ Katětov
transfer theorem from `Papers.arxiv_2308_14396.HindmanSpaces` yields the characterization of
$F_\sigma$ ideals for which a Hindman non-$\mathcal{I}$-space exists under `CH`, reducing Jones's
question on Hindman non-van der Waerden spaces to $\mathcal{W} \not\le_K \mathcal{H}$.

## Main declarations

- `exists_t1Space_separableSpace_isHindmanSpace_not_isIdealSpace`: under `CH`, if
  `I` is a free ideal on `ℕ` with `¬ IsKatetovLE I hindmanIdeal`, there exists a `T₁`
  separable Hindman space `X : Type` that is not an `I`-space and satisfies `HasUniqueSeqLimits X`
  and `HasUniqueIPLimits X`.
- `exists_isHindmanSpace_not_isIdealSpace`: projection corollary giving a Hindman
  space `X : Type` that is not an `I`-space under `CH` and
  `¬ IsKatetovLE I hindmanIdeal`.
- `not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace`: unconditional ZFC
  contrapositive showing that if an $F_\sigma$ ideal `I` admits a Hindman space `X` that is not an
  `I`-space, then `¬ IsKatetovLE I hindmanIdeal`.
- `exists_isHindmanSpace_not_isIdealSpace_iff_not_isKatetovLE`: under `CH`, for
  every free $F_\sigma$ ideal `I` on `ℕ`, a Hindman non-`I`-space exists if and only if
  `¬ IsKatetovLE I hindmanIdeal`.
- `not_isKatetovLE_vanDerWaerdenIdeal_of_isHindmanSpace`: unconditional ZFC
  reduction showing that any Hindman non-van der Waerden space witnesses
  `¬ IsKatetovLE vanDerWaerdenIdeal hindmanIdeal`.
- `exists_isHindmanSpace_not_isVanDerWaerdenSpace_iff_not_isKatetovLE`: under
  `CH`, a Hindman space that is not a van der Waerden space exists if and only if
  `¬ IsKatetovLE vanDerWaerdenIdeal hindmanIdeal`.

## Source correspondence

Corresponds to `paper.tex`:
- Abstract item 1 and Section 1 overview (lines 152–162, 218–231):
  `exists_isHindmanSpace_not_isIdealSpace`,
  `exists_isHindmanSpace_not_isIdealSpace_iff_not_isKatetovLE`,
  `exists_isHindmanSpace_not_isVanDerWaerdenSpace_iff_not_isKatetovLE`.
- Theorem 2.5 (lines 406–575):
  `exists_t1Space_separableSpace_isHindmanSpace_not_isIdealSpace`.
- Corollary 2.8 and Jones's reduction (lines 605–619):
  `not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace` proves the object-level ZFC
  implication `(∃ X, IsHindmanSpace X ∧ ¬ IsIdealSpace I X) → ¬ IsKatetovLE I hindmanIdeal`
  (supporting the metatheoretic consistency direction `(3) → (1)` alongside Shoenfield
  $\Sigma^1_2$ absoluteness), `exists_isHindmanSpace_not_isIdealSpace` yields
  `(1) → (2)` (`¬ IsKatetovLE I hindmanIdeal → (Cardinal.ContinuumHypothesis → ...)`)
  unconditionally in ZFC,
  `exists_isHindmanSpace_not_isIdealSpace_iff_not_isKatetovLE` proves the
  equivalence under `Cardinal.ContinuumHypothesis`, and
  `not_isKatetovLE_vanDerWaerdenIdeal_of_isHindmanSpace` together with
  `exists_isHindmanSpace_not_isVanDerWaerdenSpace_iff_not_isKatetovLE` give
  Jones's reduction for $\mathcal{W}$.
-/

public section

open Cardinal
open scoped Finset

namespace Papers.arxiv_2308_14396

/-! ### 1. Countable ordinals `ω₁` and `CH` enumeration of Hindman-small fiber pairs -/

section KatetovConstruction

private abbrev Omega1 : Type :=
  (Ordinal.omega 1 : Ordinal.{0}).ToType

private lemma mk_omega1 : #Omega1 = Cardinal.aleph 1 := by
  change #((Ordinal.omega 1 : Ordinal.{0}).ToType) = Cardinal.aleph 1
  rw [← Cardinal.ord_aleph 1, Cardinal.mk_ord_toType]

private lemma countable_Iio_omega1 (α : Omega1) : Countable (Set.Iio α) := by
  let e : Omega1 ≃o Set.Iio (Ordinal.omega 1 : Ordinal.{0}) :=
    (Ordinal.ToType.mk (o := (Ordinal.omega 1 : Ordinal.{0}))).symm
  have hcnt : Countable (Set.Iio (e α).1) :=
    (Cardinal.countable_Iio_of_lt_omega_one (e α).2).to_subtype
  let f : Set.Iio α → Set.Iio (e α).1 := fun β ↦ ⟨(e β.1).1, e.lt_iff_lt.mpr β.2⟩
  have hf : Function.Injective f := by
    intro β₁ β₂ h
    have h1 : (e β₁.1).1 = (e β₂.1).1 :=
      congrArg (Subtype.val : Set.Iio (e α).1 → Ordinal.{0}) h
    exact Subtype.ext (e.injective (Subtype.ext h1))
  exact hf.countable

private lemma isIPSet_of_notMem_hindmanIdeal {A : Set ℕ} (h : A ∉ hindmanIdeal) :
    IsIPSet A :=
  not_not.mp (mem_hindmanIdeal_iff.not.mp h)

private structure KatetovPair : Type where
  H : Set ℕ
  is_ip : IsIPSet H
  f : ℕ → ℕ
  fiber_mem : ∀ n : ℕ, H ∩ f ⁻¹' {n} ∈ hindmanIdeal

private instance : Nonempty KatetovPair :=
  ⟨{ H := Set.univ, is_ip := isIPSet_univ, f := id
     fiber_mem := fun n ↦ by
       have hEq : (Set.univ : Set ℕ) ∩ id ⁻¹' {n} = {n} := by ext; simp
       rw [hEq]; exact singleton_mem n }⟩

private lemma KatetovPair.preimage_Iio_mem (p : KatetovPair) (i : ℕ) :
    p.H ∩ p.f ⁻¹' Set.Iio i ∈ hindmanIdeal := by
  induction i with
  | zero =>
    have hEq : p.H ∩ p.f ⁻¹' Set.Iio 0 = ∅ := by ext; simp
    exact hEq ▸ hindmanIdeal.bot_mem
  | succ i ih =>
    refine hindmanIdeal.lower (fun m ⟨hmH, hlt⟩ ↦ ?_)
      (hindmanIdeal.sup_mem ih (p.fiber_mem i))
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h1 | h2
    · exact Or.inl ⟨hmH, h1⟩
    · exact Or.inr ⟨hmH, h2⟩

private lemma KatetovPair.preimage_finite_mem (p : KatetovPair) {s : Set ℕ} (hs : s.Finite) :
    p.H ∩ p.f ⁻¹' s ∈ hindmanIdeal := by
  classical
  let M := hs.toFinset.sup id + 1
  have hsub : p.H ∩ p.f ⁻¹' s ⊆ p.H ∩ p.f ⁻¹' Set.Iio M := fun m ⟨hmH, hms⟩ ↦
    ⟨hmH, Nat.lt_succ_of_le (Finset.le_sup (f := id) (hs.mem_toFinset.mpr hms))⟩
  exact hindmanIdeal.lower hsub (p.preimage_Iio_mem M)

private lemma exists_surjective_katetovPair (hCH : Cardinal.ContinuumHypothesis) :
    ∃ enum : Omega1 → KatetovPair, Function.Surjective enum := by
  classical
  let encode : KatetovPair → (ℕ → Bool) := fun p k ↦
    if k % 2 = 0 then decide (k / 2 ∈ p.H)
    else decide (p.f (Nat.unpair (k / 2)).1 = (Nat.unpair (k / 2)).2)
  have hencode_inj : Function.Injective encode := by
    intro p₁ p₂ h
    have hH : p₁.H = p₂.H := by
      ext m; have hm := congrFun h (2 * m)
      have hmod : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
      have hdiv : (2 * m) / 2 = m := Nat.mul_div_right m (by decide : 0 < 2)
      dsimp only [encode] at hm
      rwa [ite_eq_left hmod, ite_eq_left hmod, hdiv, decide_eq_decide] at hm
    have hf : p₁.f = p₂.f := by
      ext m; let k := 2 * Nat.pair m (p₁.f m) + 1; have hk := congrFun h k
      have hmod : k % 2 ≠ 0 := by omega
      have hdiv : k / 2 = Nat.pair m (p₁.f m) := by omega
      dsimp only [encode] at hk
      rw [ite_eq_right hmod, ite_eq_right hmod, hdiv, Nat.unpair_pair, decide_eq_decide] at hk
      exact (hk.mp rfl).symm
    cases p₁; cases p₂; cases hH; cases hf; rfl
  have hcantor : #(ℕ → Bool) = Cardinal.continuum.{0} := by
    rw [Cardinal.mk_arrow, Cardinal.mk_fintype Bool, Cardinal.mk_nat]
    have hcard : (Fintype.card Bool : Cardinal.{0}) = 2 := by norm_num
    rw [hcard, Cardinal.lift_id, Cardinal.lift_id, Cardinal.two_power_aleph0]
  have hle : #KatetovPair ≤ #Omega1 :=
    (Cardinal.mk_le_of_injective hencode_inj).trans_eq
      (hcantor.trans ((Cardinal.continuumHypothesis_iff.mp hCH).trans mk_omega1.symm))
  obtain ⟨j⟩ := (Cardinal.le_def KatetovPair Omega1).mp hle
  let enum : Omega1 → KatetovPair := fun α ↦
    if h : ∃ p : KatetovPair, j p = α then h.choose else Classical.arbitrary KatetovPair
  refine ⟨enum, fun p ↦ ⟨j p, ?_⟩⟩
  have hex : ∃ q : KatetovPair, j q = j p := ⟨p, rfl⟩
  dsimp only [enum]; rw [dite_eq_left hex]; exact j.injective hex.choose_spec

/-! ### 2. Transfinite construction of the very sparse family `D : Omega1 → Set ℕ` -/

private lemma exists_base_verySparse (p : KatetovPair) {I : Order.Ideal (Set ℕ)}
    (hKat : ¬ IsKatetovLE I hindmanIdeal) :
    ∃ D₀ : Set ℕ, IsVerySparseFS D₀ ∧ finiteSums D₀ ⊆ p.H ∧ p.f '' finiteSums D₀ ∈ I := by
  obtain ⟨ψ, -, hψ⟩ := p.is_ip.exists_homogeneity_map
  have hnot_all : ¬ ∀ C ∈ I, (p.f ∘ ψ) ⁻¹' C ∈ hindmanIdeal := fun hall ↦
    hKat (isKatetovLE_iff.mpr ⟨p.f ∘ ψ, hall⟩)
  push Not at hnot_all
  rcases hnot_all with ⟨C, hCI, hnotH⟩
  have hIP : IsIPSet (ψ ⁻¹' (p.f ⁻¹' C)) := isIPSet_of_notMem_hindmanIdeal hnotH
  obtain ⟨D₀, hVS, hsub⟩ := hψ (p.f ⁻¹' C) hIP
  refine ⟨D₀, hVS, fun m hm ↦ (hsub hm).1, I.lower ?_ hCI⟩
  rintro _ ⟨m, hm, rfl⟩
  exact (hsub hm).2

private lemma exists_next_avoiding_step (p : KatetovPair) {D₀ S R : Set ℕ}
    (hSD₀ : finiteSums S ⊆ finiteSums D₀) (hD₀H : finiteSums D₀ ⊆ p.H) (i : ℕ)
    (hR : finiteSums S \ p.f ⁻¹' R ∉ hindmanIdeal) :
    ∃ E : Set ℕ, E.Infinite ∧ finiteSums E ⊆ finiteSums S ∧
      Disjoint (finiteSums E) (p.f ⁻¹' (Set.Iio i ∪ R)) := by
  have hIP : IsIPSet (finiteSums S \ p.f ⁻¹' R) := isIPSet_of_notMem_hindmanIdeal hR
  rcases isIPSet_iff.mp hIP with ⟨G, hGinf, hGsub⟩
  have hnotIP : ¬ IsIPSet (p.H ∩ p.f ⁻¹' Set.Iio i) :=
    mem_hindmanIdeal_iff.mp (p.preimage_Iio_mem i)
  obtain ⟨E, hEinf, hEsub⟩ := Infinite.exists_infinite_finiteSums_subset_sdiff hGinf hnotIP
  refine ⟨E, hEinf, fun m hm ↦ (hGsub (hEsub hm).1).1, Set.disjoint_left.mpr fun m hm hpre ↦ ?_⟩
  have hmG := hGsub (hEsub hm).1
  have hmH : m ∈ p.H := hD₀H (hSD₀ hmG.1)
  rcases hpre with hi | hRm
  · exact (hEsub hm).2 ⟨hmH, hi⟩
  · exact hmG.2 hRm

private lemma exists_step_case_p1 (enum : Omega1 → KatetovPair) (α : Omega1)
    (recD : ∀ β < α, Set ℕ) {D₀ : Set ℕ} (hVS₀ : IsVerySparseFS D₀)
    (hD₀H : finiteSums D₀ ⊆ (enum α).H) {I : Order.Ideal (Set ℕ)}
    (hD₀I : (enum α).f '' finiteSums D₀ ∈ I)
    (hP1 : ∀ (D' : Set ℕ), D'.Infinite → ∀ (β : Omega1) (hβ : β < α),
      finiteSums D' ⊆ finiteSums D₀ →
      ∃ k : ℕ, finiteSums D' \
        (enum α).f ⁻¹' ((enum β).f '' finiteSums (recD β hβ \ Set.Iio k)) ∉
          hindmanIdeal) :
    ∃ S : Set ℕ, IsVerySparseFS S ∧ finiteSums S ⊆ (enum α).H ∧
      (enum α).f '' finiteSums S ∈ I ∧
      ∀ (β : Omega1) (hβ : β < α) (i : ℕ), ∃ k : ℕ,
        Disjoint ((enum α).f '' finiteSums (S \ Set.Iio k))
          (Set.Iio i ∪ (enum β).f '' finiteSums (recD β hβ \ Set.Iio k)) := by
  by_cases hemp : IsEmpty (Set.Iio α)
  · exact ⟨D₀, hVS₀, hD₀H, hD₀I, fun β hβ ↦ False.elim (hemp.false ⟨β, hβ⟩)⟩
  · have hne : Nonempty (Set.Iio α) := not_isEmpty_iff.mp hemp
    have _ : Countable (Set.Iio α) := countable_Iio_omega1 α
    obtain ⟨pairEnum, hpair_surj⟩ := exists_surjective_nat (Set.Iio α × ℕ)
    let recD' : Set.Iio α → Set ℕ := fun b ↦ recD b.1 b.2
    let ChainElem := {T : Set ℕ // T.Infinite ∧ finiteSums T ⊆ finiteSums D₀}
    have hnext : ∀ (n : ℕ) (T : ChainElem), ∃ (E : Set ℕ) (k : ℕ),
        E.Infinite ∧ finiteSums E ⊆ finiteSums T.1 ∧
          Disjoint (finiteSums E) ((enum α).f ⁻¹' (Set.Iio (pairEnum n).2 ∪
            (enum (pairEnum n).1.1).f '' finiteSums (recD' (pairEnum n).1 \ Set.Iio k))) := by
      intro n T
      obtain ⟨k, hk⟩ := hP1 T.1 T.2.1 (pairEnum n).1.1 (pairEnum n).1.2 T.2.2
      obtain ⟨E, hEinf, hET, hdisj⟩ :=
        exists_next_avoiding_step (enum α) T.2.2 hD₀H (pairEnum n).2 hk
      exact ⟨E, k, hEinf, hET, hdisj⟩
    let step : ℕ → ChainElem → ChainElem := fun n T ↦
      ⟨(hnext n T).choose, (hnext n T).choose_spec.choose_spec.1,
        (hnext n T).choose_spec.choose_spec.2.1.trans T.2.2⟩
    let seq : ℕ → ChainElem := Nat.rec ⟨D₀, hVS₀.infinite, Set.Subset.rfl⟩ step
    have hAnt : ∀ n : ℕ, finiteSums (seq (n + 1)).1 ⊆ finiteSums (seq n).1 := fun n ↦
      (hnext n (seq n)).choose_spec.choose_spec.2.1
    obtain ⟨E', hE'inf, hE'sub, htail⟩ :=
      hVS₀.exists_infinite_finiteSums_sdiff_subset (fun n ↦ (seq n).2.1) hAnt
    obtain ⟨S, hSE', hVSS⟩ := Infinite.exists_subset_isVerySparseFS hE'inf
    have hSD₀ : finiteSums S ⊆ finiteSums D₀ := (finiteSums_mono hSE').trans hE'sub
    refine ⟨S, hVSS, hSD₀.trans hD₀H, I.lower (Set.image_mono hSD₀) hD₀I, fun β hβ i ↦ ?_⟩
    obtain ⟨n, hn⟩ := hpair_surj (⟨β, hβ⟩, i)
    have hn1 : (pairEnum n).1 = ⟨β, hβ⟩ := congrArg Prod.fst hn
    have hn2 : (pairEnum n).2 = i := congrArg Prod.snd hn
    let k₀ := (hnext n (seq n)).choose_spec.choose
    have hdisj₀ : Disjoint (finiteSums (seq (n + 1)).1) ((enum α).f ⁻¹' (Set.Iio (pairEnum n).2 ∪
        (enum (pairEnum n).1.1).f '' finiteSums (recD' (pairEnum n).1 \ Set.Iio k₀))) :=
      (hnext n (seq n)).choose_spec.choose_spec.2.2
    obtain ⟨l, hl⟩ := htail (n + 1)
    refine ⟨max k₀ l, Set.disjoint_left.mpr ?_⟩
    rintro _ ⟨m, hm, rfl⟩ hmem
    have hm_seq : m ∈ finiteSums (seq (n + 1)).1 :=
      hl (finiteSums_mono (D₁ := S \ Set.Iio (max k₀ l)) (D₂ := E' \ Set.Iio l)
        (fun x hx ↦ ⟨hSE' hx.1, fun hlt ↦ hx.2 (lt_of_lt_of_le hlt (le_max_right k₀ l))⟩) hm)
    refine Set.disjoint_left.mp hdisj₀ hm_seq ?_
    rw [hn1, hn2]
    rcases hmem with hi_mem | ⟨r, hr, hfr⟩
    · exact Or.inl hi_mem
    · refine Or.inr ⟨r, finiteSums_mono (D₁ := recD β hβ \ Set.Iio (max k₀ l))
        (D₂ := recD β hβ \ Set.Iio k₀) ?_ hr, hfr⟩
      exact fun x hx ↦ ⟨hx.1, fun hlt ↦ hx.2 (lt_of_lt_of_le hlt (le_max_left k₀ l))⟩

private lemma exists_step_case_p2 (enum : Omega1 → KatetovPair) (α : Omega1)
    (recD : ∀ β < α, Set ℕ) {D₀ : Set ℕ} (hD₀H : finiteSums D₀ ⊆ (enum α).H)
    {I : Order.Ideal (Set ℕ)} (hD₀I : (enum α).f '' finiteSums D₀ ∈ I)
    {D' : Set ℕ} (hD'inf : D'.Infinite) {β : Omega1} (hβ : β < α)
    (hD'D₀ : finiteSums D' ⊆ finiteSums D₀)
    (hP2 : ∀ k : ℕ, finiteSums D' \
      (enum α).f ⁻¹' ((enum β).f '' finiteSums (recD β hβ \ Set.Iio k)) ∈
        hindmanIdeal) :
    ∃ S : Set ℕ, IsVerySparseFS S ∧ finiteSums S ⊆ (enum α).H ∧
      (enum α).f '' finiteSums S ∈ I ∧
      ∃ (γ : Omega1) (hγ : γ < α), ∀ k : ℕ, ∃ n : ℕ,
        (enum α).f '' finiteSums (S \ Set.Iio n) ⊆
          (enum γ).f '' finiteSums (recD γ hγ \ Set.Iio k) \ Set.Iio k := by
  let A : ℕ → Set ℕ := fun k ↦ finiteSums D' \
    (enum α).f ⁻¹' ((enum β).f '' finiteSums (recD β hβ \ Set.Iio k) \ Set.Iio k)
  have hA_mem : ∀ k : ℕ, A k ∈ hindmanIdeal := fun k ↦
    hindmanIdeal.lower (fun m ⟨hmD', hm_not⟩ ↦ by
      by_cases hlt : (enum α).f m < k
      · exact Or.inr ⟨hD₀H (hD'D₀ hmD'), hlt⟩
      · exact Or.inl ⟨hmD', fun himg ↦ hm_not ⟨himg, hlt⟩⟩)
      (hindmanIdeal.sup_mem (hP2 k) ((enum α).preimage_Iio_mem k))
  obtain ⟨D'', hD''inf, hD''sub, hdisj⟩ :=
    Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal hD'inf hA_mem
  obtain ⟨S, hSD'', hVSS⟩ := Infinite.exists_subset_isVerySparseFS hD''inf
  have hSD₀ : finiteSums S ⊆ finiteSums D₀ :=
    ((finiteSums_mono hSD'').trans hD''sub).trans hD'D₀
  refine ⟨S, hVSS, hSD₀.trans hD₀H, I.lower (Set.image_mono hSD₀) hD₀I, β, hβ, fun k ↦ ?_⟩
  obtain ⟨n, hn⟩ := hdisj k; refine ⟨n, ?_⟩; rintro _ ⟨m, hm, rfl⟩
  have hmD'' : m ∈ finiteSums (D'' \ Set.Iio n) :=
    finiteSums_mono (D₁ := S \ Set.Iio n) (D₂ := D'' \ Set.Iio n)
      (fun x hx ↦ ⟨hSD'' hx.1, hx.2⟩) hm
  exact Classical.byContradiction fun hnot ↦
    Set.disjoint_left.mp hn hmD'' ⟨hD''sub (finiteSums_mono Set.sdiff_subset hmD''), hnot⟩

private abbrev StepSpec (enum : Omega1 → KatetovPair) (I : Order.Ideal (Set ℕ)) (α : Omega1)
    (recD : ∀ β < α, Set ℕ) (S : Set ℕ) : Prop :=
  IsVerySparseFS S ∧ finiteSums S ⊆ (enum α).H ∧ (enum α).f '' finiteSums S ∈ I ∧
    ((∀ (β : Omega1) (hβ : β < α) (i : ℕ), ∃ k : ℕ,
        Disjoint ((enum α).f '' finiteSums (S \ Set.Iio k))
          (Set.Iio i ∪ (enum β).f '' finiteSums (recD β hβ \ Set.Iio k))) ∨
      (∃ (β : Omega1) (hβ : β < α), ∀ k : ℕ, ∃ n : ℕ,
        (enum α).f '' finiteSums (S \ Set.Iio n) ⊆
          (enum β).f '' finiteSums (recD β hβ \ Set.Iio k) \ Set.Iio k))

private lemma exists_step_verySparse (enum : Omega1 → KatetovPair) {I : Order.Ideal (Set ℕ)}
    (hKat : ¬ IsKatetovLE I hindmanIdeal) (α : Omega1) (recD : ∀ β < α, Set ℕ) :
    ∃ S : Set ℕ, StepSpec enum I α recD S := by
  obtain ⟨D₀, hVS₀, hD₀H, hD₀I⟩ := exists_base_verySparse (enum α) hKat
  by_cases hP1 : ∀ (D' : Set ℕ), D'.Infinite → ∀ (β : Omega1) (hβ : β < α),
      finiteSums D' ⊆ finiteSums D₀ → ∃ k : ℕ, finiteSums D' \
        (enum α).f ⁻¹' ((enum β).f '' finiteSums (recD β hβ \ Set.Iio k)) ∉
          hindmanIdeal
  · obtain ⟨S, hVS, hSH, hSI, hW1⟩ := exists_step_case_p1 enum α recD hVS₀ hD₀H hD₀I hP1
    exact ⟨S, hVS, hSH, hSI, Or.inl hW1⟩
  · push Not at hP1
    rcases hP1 with ⟨D', hD'inf, β, hβ, hD'D₀, hP2⟩
    obtain ⟨S, hVS, hSH, hSI, hW2⟩ := exists_step_case_p2 enum α recD hD₀H hD₀I hD'inf hβ hD'D₀ hP2
    exact ⟨S, hVS, hSH, hSI, Or.inr hW2⟩

private structure KatetovTree (I : Order.Ideal (Set ℕ)) : Type where
  enum : Omega1 → KatetovPair
  enum_surj : Function.Surjective enum
  D : Omega1 → Set ℕ
  isVerySparseFS_set : ∀ α : Omega1, IsVerySparseFS (D α)
  finiteSums_subset : ∀ α : Omega1, finiteSums (D α) ⊆ (enum α).H
  image_finiteSums_mem : ∀ α : Omega1, (enum α).f '' finiteSums (D α) ∈ I
  w1_or_w2 : ∀ α : Omega1,
    (∀ β < α, ∀ i : ℕ, ∃ k : ℕ,
      Disjoint ((enum α).f '' finiteSums (D α \ Set.Iio k))
        (Set.Iio i ∪ (enum β).f '' finiteSums (D β \ Set.Iio k))) ∨
    (∃ β < α, ∀ k : ℕ, ∃ n : ℕ,
      (enum α).f '' finiteSums (D α \ Set.Iio n) ⊆
        (enum β).f '' finiteSums (D β \ Set.Iio k) \ Set.Iio k)

private lemma nonempty_katetovTree (hCH : Cardinal.ContinuumHypothesis)
    {I : Order.Ideal (Set ℕ)} (hKat : ¬ IsKatetovLE I hindmanIdeal) :
    Nonempty (KatetovTree I) := by
  obtain ⟨enum, henum⟩ := exists_surjective_katetovPair hCH
  let D : Omega1 → Set ℕ :=
    WellFounded.fix wellFounded_lt fun α recD ↦ (exists_step_verySparse enum hKat α recD).choose
  have hD_spec : ∀ α : Omega1, StepSpec enum I α (fun β _ ↦ D β) (D α) := fun α ↦ by
    have hfix : D α = (exists_step_verySparse enum hKat α (fun β _ ↦ D β)).choose :=
      WellFounded.fix_eq wellFounded_lt _ α
    rw [hfix]; exact (exists_step_verySparse enum hKat α (fun β _ ↦ D β)).choose_spec
  refine ⟨{ enum := enum, enum_surj := henum, D := D, isVerySparseFS_set := fun α ↦ (hD_spec α).1
            finiteSums_subset := fun α ↦ (hD_spec α).2.1
            image_finiteSums_mem := fun α ↦ (hD_spec α).2.2.1, w1_or_w2 := fun α ↦ ?_ }⟩
  rcases (hD_spec α).2.2.2 with h1 | ⟨β, hβ, h2⟩
  · exact Or.inl h1
  · exact Or.inr ⟨β, hβ, h2⟩

/-! ### 3. Active nodes, tail images, and the topological space `KatetovSpace` -/

private def KatetovTree.tailImage {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (α : Omega1)
    (k : ℕ) : Set ℕ :=
  (K.enum α).f '' finiteSums (K.D α \ Set.Iio k)

private lemma KatetovTree.tailImage_antitone {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    (α : Omega1) : Antitone (K.tailImage α) := fun _ _ hk ↦
  Set.image_mono (finiteSums_mono fun _ hx ↦ ⟨hx.1, fun hlt ↦ hx.2 (lt_of_lt_of_le hlt hk)⟩)

private lemma KatetovTree.tailImage_zero {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    (α : Omega1) : K.tailImage α 0 = (K.enum α).f '' finiteSums (K.D α) := by
  change (K.enum α).f '' finiteSums (K.D α \ Set.Iio 0) = _; congr 2; ext; simp

private lemma KatetovTree.tailImage_infinite {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    (α : Omega1) (k : ℕ) : (K.tailImage α k).Infinite := by
  intro hfin
  have hD_inf : (K.D α \ Set.Iio k).Infinite :=
    (K.isVerySparseFS_set α).infinite.sdiff (Set.finite_lt_nat k)
  have hIP : IsIPSet (finiteSums (K.D α \ Set.Iio k)) := Infinite.isIPSet_finiteSums hD_inf
  have hmem : finiteSums (K.D α \ Set.Iio k) ∈ hindmanIdeal := by
    refine hindmanIdeal.lower ?_ ((K.enum α).preimage_finite_mem hfin)
    intro m hm
    exact ⟨K.finiteSums_subset α (finiteSums_mono Set.sdiff_subset hm), ⟨m, hm, rfl⟩⟩
  exact (mem_hindmanIdeal_iff.mp hmem) hIP

private def KatetovTree.nodes {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) : Set Omega1 :=
  {α : Omega1 | ∀ β < α, ∀ i : ℕ, ∃ k : ℕ,
    Disjoint (K.tailImage α k) (Set.Iio i ∪ K.tailImage β k)}

private lemma KatetovTree.disjoint_tailImage_of_ne {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    {α β : K.nodes} (hne : α ≠ β) :
    ∃ k : ℕ, Disjoint (K.tailImage α.1 k) (K.tailImage β.1 k) := by
  have hval : α.1 ≠ β.1 := fun h ↦ hne (Subtype.ext h)
  rcases lt_trichotomy α.1 β.1 with hlt | heq | hgt
  · obtain ⟨k, hk⟩ := β.2 α.1 hlt 0
    exact ⟨k, (hk.mono_right Set.subset_union_right).symm⟩
  · exact absurd heq hval
  · obtain ⟨k, hk⟩ := α.2 β.1 hgt 0
    exact ⟨k, hk.mono_right Set.subset_union_right⟩

private lemma KatetovTree.exists_lt_mem_nodes_of_notMem {I : Order.Ideal (Set ℕ)}
    (K : KatetovTree I) {α : Omega1} (hα : α ∉ K.nodes) :
    ∃ β : K.nodes, β.1 < α ∧ ∀ k : ℕ, ∃ n : ℕ, K.tailImage α n ⊆ K.tailImage β.1 k \ Set.Iio k := by
  let S : Set Omega1 :=
    {β : Omega1 | β < α ∧ ∀ k : ℕ, ∃ n : ℕ, K.tailImage α n ⊆ K.tailImage β k \ Set.Iio k}
  have hS : S.Nonempty := by
    rcases K.w1_or_w2 α with h1 | ⟨β, hβ, h2⟩
    · exact absurd h1 hα
    · exact ⟨β, hβ, h2⟩
  let β₀ : Omega1 := WellFounded.min wellFounded_lt S hS
  have hβ₀_mem : β₀ ∈ S := WellFounded.min_mem wellFounded_lt S hS
  have hβ₀_node : β₀ ∈ K.nodes := by
    by_contra hnot
    rcases K.w1_or_w2 β₀ with h1 | ⟨γ, hγ, h2⟩
    · exact hnot h1
    · have hγ_mem : γ ∈ S := by
        refine ⟨hγ.trans hβ₀_mem.1, fun k ↦ ?_⟩
        obtain ⟨m, hm⟩ := h2 k
        obtain ⟨n, hn⟩ := hβ₀_mem.2 m
        exact ⟨n, hn.trans (Set.sdiff_subset.trans hm)⟩
      exact WellFounded.not_lt_min wellFounded_lt S hγ_mem hγ
  exact ⟨⟨β₀, hβ₀_node⟩, hβ₀_mem.1, hβ₀_mem.2⟩

private inductive KatetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) : Type
  | nat (n : ℕ)
  | node (α : K.nodes)
  | infty

private def KatetovTree.basicNode {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (α : K.nodes)
    (k : ℕ) : Set (KatetovSpace K) :=
  {.node α} ∪ (KatetovSpace.nat '' (K.tailImage α.1 k \ Set.Iio k))

private def KatetovTree.basicInfty {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    (F : Finset K.nodes) (k : K.nodes → ℕ) : Set (KatetovSpace K) :=
  {.infty} ∪ ⋃ α ∈ ({β : K.nodes | β ∉ F} : Set K.nodes), K.basicNode α (k α)

private lemma KatetovTree.basicNode_antitone {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    (α : K.nodes) : Antitone (K.basicNode α) := by
  intro k₁ k₂ hk x hx
  rcases hx with rfl | ⟨m, ⟨hm_img, hm_ge⟩, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨m, ⟨K.tailImage_antitone α.1 hk hm_img, fun hlt ↦ hm_ge (lt_of_lt_of_le hlt hk)⟩,
      rfl⟩

private instance instTopologicalSpaceKatetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) :
    TopologicalSpace (KatetovSpace K) where
  IsOpen U :=
    (∀ α : K.nodes, .node α ∈ U → ∃ k : ℕ, K.basicNode α k ⊆ U) ∧
      (.infty ∈ U → {α : K.nodes | .node α ∉ U}.Finite)
  isOpen_univ := ⟨fun _ _ ↦ ⟨0, Set.subset_univ _⟩, fun _ ↦ by simp⟩
  isOpen_inter U V hU hV := by
    refine ⟨fun α hα ↦ ?_, fun hinf ↦ ?_⟩
    · obtain ⟨k₁, hk₁⟩ := hU.1 α hα.1
      obtain ⟨k₂, hk₂⟩ := hV.1 α hα.2
      exact ⟨max k₁ k₂, Set.subset_inter
        ((K.basicNode_antitone α (le_max_left k₁ k₂)).trans hk₁)
        ((K.basicNode_antitone α (le_max_right k₁ k₂)).trans hk₂)⟩
    · refine ((hU.2 hinf.1).union (hV.2 hinf.2)).subset fun α hnot ↦ ?_
      by_cases hαU : .node α ∈ U
      · exact Or.inr fun hαV ↦ hnot ⟨hαU, hαV⟩
      · exact Or.inl hαU
  isOpen_sUnion s hs := by
    refine ⟨fun α hα ↦ ?_, fun hinf ↦ ?_⟩
    · rcases Set.mem_sUnion.mp hα with ⟨U, hUs, hαU⟩
      obtain ⟨k, hk⟩ := (hs U hUs).1 α hαU
      exact ⟨k, hk.trans (Set.subset_sUnion_of_mem hUs)⟩
    · rcases Set.mem_sUnion.mp hinf with ⟨U, hUs, hinfU⟩
      exact ((hs U hUs).2 hinfU).subset fun α hnot hαU ↦
        hnot (Set.mem_sUnion_of_mem hαU hUs)

private lemma isOpen_singleton_nat {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (n : ℕ) :
    IsOpen ({KatetovSpace.nat n} : Set (KatetovSpace K)) :=
  ⟨fun _ h ↦ False.elim (by cases h), fun h ↦ False.elim (by cases h)⟩

private lemma isOpen_basicNode {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (α : K.nodes)
    (k : ℕ) : IsOpen (K.basicNode α k) := by
  refine ⟨fun β hβ ↦ ?_, fun hinf ↦ ?_⟩
  · rcases hβ with h1 | ⟨m, -, hm⟩
    · cases h1; exact ⟨k, Set.Subset.rfl⟩
    · cases hm
  · rcases hinf with h1 | ⟨m, -, hm⟩
    · cases h1
    · cases hm

private lemma isOpen_basicInfty {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (F : Finset K.nodes)
    (k : K.nodes → ℕ) : IsOpen (K.basicInfty F k) := by
  refine ⟨fun β hβ ↦ ?_, fun _ ↦ F.finite_toSet.subset fun α hnot ↦ ?_⟩
  · rcases hβ with h1 | hU
    · cases h1
    · rcases Set.mem_iUnion₂.mp hU with ⟨α, hαF, hnode | ⟨m, -, hm⟩⟩
      · cases hnode; exact ⟨k β, fun x hx ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨β, hαF, hx⟩)⟩
      · cases hm
  · exact Classical.byContradiction fun hαF ↦
      hnot (Or.inr (Set.mem_iUnion₂.mpr ⟨α, hαF, Or.inl rfl⟩))

private lemma mem_nhds_node_iff {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) (α : K.nodes)
    {U : Set (KatetovSpace K)} :
    U ∈ nhds (.node α) ↔ ∃ k : ℕ, K.basicNode α k ⊆ U := by
  refine ⟨fun hU ↦ ?_, fun ⟨k, hk⟩ ↦
    Filter.mem_of_superset ((isOpen_basicNode K α k).mem_nhds (Or.inl rfl)) hk⟩
  obtain ⟨W, hWU, hWo, hαW⟩ := mem_nhds_iff.mp hU
  obtain ⟨k, hk⟩ := hWo.1 α hαW
  exact ⟨k, hk.trans hWU⟩

private lemma mem_nhds_infty_iff {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    {U : Set (KatetovSpace K)} :
    U ∈ nhds .infty ↔ ∃ (F : Finset K.nodes) (k : K.nodes → ℕ), K.basicInfty F k ⊆ U := by
  classical
  refine ⟨fun hU ↦ ?_, fun ⟨F, k, hk⟩ ↦
    Filter.mem_of_superset ((isOpen_basicInfty K F k).mem_nhds (Or.inl rfl)) hk⟩
  obtain ⟨W, hWU, hWo, hinfW⟩ := mem_nhds_iff.mp hU
  have hfin : {α : K.nodes | .node α ∉ W}.Finite := hWo.2 hinfW
  let F := hfin.toFinset
  have hex : ∀ α : K.nodes, α ∉ F → ∃ k : ℕ, K.basicNode α k ⊆ W := fun α hαF ↦
    hWo.1 α (Classical.byContradiction fun hnot ↦ hαF (hfin.mem_toFinset.mpr hnot))
  let kFn : K.nodes → ℕ := fun α ↦ if h : α ∉ F then (hex α h).choose else 0
  refine ⟨F, kFn, fun x hx ↦ hWU ?_⟩
  rcases hx with rfl | hU_mem
  · exact hinfW
  · rcases Set.mem_iUnion₂.mp hU_mem with ⟨α, hαF, hxα⟩
    rw [show kFn α = (hex α hαF).choose from dite_eq_left hαF] at hxα
    exact (hex α hαF).choose_spec hxα

private lemma KatetovTree.exists_basicInfty_avoiding_of_sdiff_finite {I : Order.Ideal (Set ℕ)}
    (K : KatetovTree I) (γ : K.nodes) {C : Set ℕ}
    (hC : ∀ k : ℕ, (C \ K.tailImage γ.1 k).Finite) :
    ∃ U : Set (KatetovSpace K), IsOpen U ∧ .infty ∈ U ∧ .node γ ∉ U ∧
      ∀ m ∈ C, KatetovSpace.nat m ∉ U := by
  classical
  have hex_k : ∀ β : K.nodes, β ≠ γ →
      ∃ kb : ℕ, ∀ m ∈ C, KatetovSpace.nat m ∉ K.basicNode β kb := by
    intro β hβγ
    obtain ⟨k₀, hdisj⟩ := K.disjoint_tailImage_of_ne hβγ
    have hfin := hC k₀
    let kb := max k₀ (hfin.toFinset.sup id + 1)
    refine ⟨kb, fun m hmC hmem ↦ ?_⟩
    rcases hmem with hnode | ⟨r, ⟨hr_img, hr_ge⟩, heq⟩
    · cases hnode
    · cases heq
      have hm_β0 : m ∈ K.tailImage β.1 k₀ := K.tailImage_antitone β.1 (le_max_left _ _) hr_img
      have hm_not_γ0 : m ∉ K.tailImage γ.1 k₀ := fun hγ0 ↦ Set.disjoint_left.mp hdisj hm_β0 hγ0
      have hm_fin : m ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hmC, hm_not_γ0⟩
      exact hr_ge (lt_of_lt_of_le (Nat.lt_succ_of_le (Finset.le_sup (f := id) hm_fin))
        (le_max_right _ _))
  let kFn : K.nodes → ℕ := fun β ↦ if h : β ≠ γ then (hex_k β h).choose else 0
  refine ⟨K.basicInfty {γ} kFn, isOpen_basicInfty K {γ} kFn, Or.inl rfl, ?_, ?_⟩
  · rintro (h1 | hU)
    · cases h1
    · rcases Set.mem_iUnion₂.mp hU with ⟨β, hβF, hnode | ⟨m, -, hm⟩⟩
      · cases hnode; exact hβF (Finset.mem_singleton_self γ)
      · cases hm
  · intro m hmC hmem
    rcases hmem with h1 | hU
    · cases h1
    · rcases Set.mem_iUnion₂.mp hU with ⟨β, hβF, hmemβ⟩
      have hne : β ≠ γ := fun h ↦ hβF (Finset.mem_singleton.mpr h)
      rw [show kFn β = (hex_k β hne).choose from dite_eq_left hne] at hmemβ
      exact (hex_k β hne).choose_spec m hmC hmemβ

/-! ### 4. Verification of the six topological properties of `KatetovSpace` -/

private lemma t1Space_katetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) :
    T1Space (KatetovSpace K) := by
  rw [t1Space_iff_exists_open]
  intro x y hxy
  cases x with
  | nat n =>
    exact ⟨{.nat n}, isOpen_singleton_nat K n, rfl, fun h ↦ hxy (Set.mem_singleton_iff.mp h).symm⟩
  | node α =>
    cases y with
    | nat m =>
      refine ⟨K.basicNode α (m + 1), isOpen_basicNode K α (m + 1), Or.inl rfl, ?_⟩
      rintro (h1 | ⟨r, ⟨-, hr⟩, heq⟩)
      · cases h1
      · cases heq; exact hr (Nat.lt_succ_self m)
    | node β =>
      refine ⟨K.basicNode α 0, isOpen_basicNode K α 0, Or.inl rfl, ?_⟩
      rintro (h1 | ⟨r, -, heq⟩)
      · exact hxy h1.symm
      · cases heq
    | infty =>
      refine ⟨K.basicNode α 0, isOpen_basicNode K α 0, Or.inl rfl, ?_⟩
      rintro (h1 | ⟨r, -, heq⟩)
      · cases h1
      · cases heq
  | infty =>
    cases y with
    | nat m =>
      refine ⟨K.basicInfty ∅ (fun _ ↦ m + 1), isOpen_basicInfty K ∅ _, Or.inl rfl, ?_⟩
      rintro (h1 | hU)
      · cases h1
      · rcases Set.mem_iUnion₂.mp hU with ⟨α, -, hnode | ⟨r, ⟨-, hr⟩, heq⟩⟩
        · cases hnode
        · cases heq; exact hr (Nat.lt_succ_self m)
    | node β =>
      classical
      refine ⟨K.basicInfty {β} (fun _ ↦ 0), isOpen_basicInfty K {β} _, Or.inl rfl, ?_⟩
      rintro (h1 | hU)
      · cases h1
      · rcases Set.mem_iUnion₂.mp hU with ⟨α, hα, hnode | ⟨r, -, heq⟩⟩
        · cases hnode; exact hα (Finset.mem_singleton_self β)
        · cases heq
    | infty => exact absurd rfl hxy

private lemma separableSpace_katetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) :
    TopologicalSpace.SeparableSpace (KatetovSpace K) := by
  let D_sep : Set (KatetovSpace K) := Set.range KatetovSpace.nat ∪ {KatetovSpace.infty}
  have hcnt : D_sep.Countable :=
    (Set.countable_range KatetovSpace.nat).union (Set.countable_singleton KatetovSpace.infty)
  refine ⟨⟨D_sep, hcnt, dense_iff_inter_open.mpr fun U hUo hUne ↦ ?_⟩⟩
  rcases hUne with ⟨x, hxU⟩
  cases x with
  | nat n => exact ⟨.nat n, hxU, Or.inl ⟨n, rfl⟩⟩
  | infty => exact ⟨.infty, hxU, Or.inr rfl⟩
  | node α =>
    obtain ⟨k, hk⟩ := hUo.1 α hxU
    obtain ⟨m, hm⟩ := ((K.tailImage_infinite α.1 k).sdiff (Set.finite_lt_nat k)).nonempty
    exact ⟨.nat m, hk (Or.inr ⟨m, hm, rfl⟩), Or.inl ⟨m, rfl⟩⟩

private lemma isHindmanSpace_katetovSpace_nonNat {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    {x : ℕ → KatetovSpace K} (hfiber : ∀ p : KatetovSpace K, x ⁻¹' {p} ∈ hindmanIdeal)
    (hnonNat : x ⁻¹' (Set.range KatetovSpace.nat)ᶜ ∉ hindmanIdeal) :
    ∃ D : Set ℕ, D.Infinite ∧ ∃ p : KatetovSpace K, TendstoIP x D p := by
  classical
  have hIP : IsIPSet (x ⁻¹' (Set.range KatetovSpace.nat)ᶜ) :=
    isIPSet_of_notMem_hindmanIdeal hnonNat
  rcases isIPSet_iff.mp hIP with ⟨D, hDinf, hDsub⟩
  obtain ⟨D', hD'inf, hD'sub, hdisj⟩ :=
    Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal hDinf fun m ↦ hfiber (x m)
  have havoid : ∀ α : K.nodes,
      ∃ k : ℕ, Disjoint (finiteSums (D' \ Set.Iio k)) (x ⁻¹' {.node α}) := by
    intro α
    by_cases hne : (x ⁻¹' {.node α}).Nonempty
    · rcases hne with ⟨m₀, hm₀⟩
      obtain ⟨k, hk⟩ := hdisj m₀
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hm₀
      exact ⟨k, hm₀ ▸ hk⟩
    · exact ⟨0, by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.disjoint_empty _⟩
  choose kAvoid hkAvoid using havoid
  refine ⟨D', hD'inf, .infty, tendstoIP_iff_Iio.mpr fun U hU ↦ ?_⟩
  obtain ⟨F, kFn, hkFn⟩ := (mem_nhds_infty_iff K).mp hU
  let M := F.sup kAvoid
  refine ⟨M, fun n hn ↦ hkFn ?_⟩
  have hn_notNat : x n ∉ Set.range KatetovSpace.nat :=
    hDsub (hD'sub (finiteSums_mono Set.sdiff_subset hn))
  cases hxn : x n with
  | nat r => exact absurd ⟨r, rfl⟩ (hxn ▸ hn_notNat)
  | infty => exact Or.inl rfl
  | node α =>
    have hαF : α ∉ F := by
      intro hmemF
      have hn_k : n ∈ finiteSums (D' \ Set.Iio (kAvoid α)) :=
        finiteSums_mono (D₁ := D' \ Set.Iio M) (D₂ := D' \ Set.Iio (kAvoid α))
          (fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (lt_of_lt_of_le hlt
            (Finset.le_sup (f := kAvoid) hmemF))⟩) hn
      exact Set.disjoint_left.mp (hkAvoid α) hn_k hxn
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨α, hαF, Or.inl rfl⟩)

private lemma isHindmanSpace_katetovSpace_nat {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    {x : ℕ → KatetovSpace K} (hfiber : ∀ p : KatetovSpace K, x ⁻¹' {p} ∈ hindmanIdeal)
    (hNat : x ⁻¹' Set.range KatetovSpace.nat ∉ hindmanIdeal) :
    ∃ D : Set ℕ, D.Infinite ∧ ∃ p : KatetovSpace K, TendstoIP x D p := by
  let H : Set ℕ := x ⁻¹' Set.range KatetovSpace.nat
  have hH_ip : IsIPSet H := isIPSet_of_notMem_hindmanIdeal hNat
  let g : ℕ → ℕ := fun m ↦ match x m with | .nat r => r | _ => 0
  have hgx : ∀ m ∈ H, x m = .nat (g m) := by
    rintro m ⟨r, hr⟩
    change KatetovSpace.nat r = x m at hr
    simp [g, ← hr]
  have hg_fib : ∀ r : ℕ, H ∩ g ⁻¹' {r} ∈ hindmanIdeal := by
    intro r
    refine hindmanIdeal.lower ?_ (hfiber (.nat r))
    rintro m ⟨hmH, hgr⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hgr ⊢
    rw [hgx m hmH, hgr]
  obtain ⟨α, hα_eq⟩ := K.enum_surj ⟨H, hH_ip, g, hg_fib⟩
  have hH_eq : (K.enum α).H = H := congrArg KatetovPair.H hα_eq
  have hf_eq : (K.enum α).f = g := congrArg KatetovPair.f hα_eq
  by_cases hα : α ∈ K.nodes
  · let A : ℕ → Set ℕ := fun k ↦ (K.enum α).H ∩ (K.enum α).f ⁻¹' Set.Iio k
    obtain ⟨D', hD'inf, hD'sub, hdisj⟩ :=
      Infinite.exists_infinite_finiteSums_disjoint_of_mem_hindmanIdeal
        (K.isVerySparseFS_set α).infinite (A := A) (fun k ↦ (K.enum α).preimage_Iio_mem k)
    refine ⟨D', hD'inf, .node ⟨α, hα⟩, tendstoIP_iff_Iio.mpr fun U hU ↦ ?_⟩
    obtain ⟨k, hk⟩ := (mem_nhds_node_iff K ⟨α, hα⟩).mp hU
    obtain ⟨n₁, hn₁⟩ := hdisj k
    obtain ⟨n₂, hn₂⟩ := (K.isVerySparseFS_set α).exists_finiteSums_sdiff_subset hD'inf hD'sub k
    refine ⟨max n₁ n₂, fun m hm ↦ hk ?_⟩
    have hm_Dα : m ∈ finiteSums (K.D α \ Set.Iio k) :=
      hn₂ (finiteSums_mono (D₁ := D' \ Set.Iio (max n₁ n₂)) (D₂ := D' \ Set.Iio n₂)
        (fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (lt_of_lt_of_le hlt (le_max_right n₁ n₂))⟩) hm)
    have hm_Hα : m ∈ (K.enum α).H :=
      K.finiteSums_subset α (finiteSums_mono Set.sdiff_subset hm_Dα)
    have hm_notA : m ∉ A k := Set.disjoint_left.mp hn₁
      (finiteSums_mono (D₁ := D' \ Set.Iio (max n₁ n₂)) (D₂ := D' \ Set.Iio n₁)
        (fun z hz ↦ ⟨hz.1, fun hlt ↦ hz.2 (lt_of_lt_of_le hlt (le_max_left n₁ n₂))⟩) hm)
    have hgm_ge : (K.enum α).f m ∉ Set.Iio k := fun hlt ↦ hm_notA ⟨hm_Hα, hlt⟩
    rw [hgx m (hH_eq ▸ hm_Hα), ← hf_eq]
    exact Or.inr ⟨(K.enum α).f m, ⟨⟨m, hm_Dα, rfl⟩, hgm_ge⟩, rfl⟩
  · obtain ⟨β, -, hsub⟩ := K.exists_lt_mem_nodes_of_notMem hα
    refine ⟨K.D α, (K.isVerySparseFS_set α).infinite, .node β, tendstoIP_iff_Iio.mpr fun U hU ↦ ?_⟩
    obtain ⟨k, hk⟩ := (mem_nhds_node_iff K β).mp hU
    obtain ⟨n, hn⟩ := hsub k
    refine ⟨n, fun m hm ↦ hk ?_⟩
    have hm_Hα : m ∈ (K.enum α).H :=
      K.finiteSums_subset α (finiteSums_mono Set.sdiff_subset hm)
    rw [hgx m (hH_eq ▸ hm_Hα), ← hf_eq]
    exact Or.inr ⟨(K.enum α).f m, hn ⟨m, hm, rfl⟩, rfl⟩

private lemma isHindmanSpace_katetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) :
    IsHindmanSpace (KatetovSpace K) := by
  rw [isHindmanSpace_iff]
  intro x
  by_cases hex : ∃ p : KatetovSpace K, x ⁻¹' {p} ∉ hindmanIdeal
  · rcases hex with ⟨p, hp⟩
    rcases isIPSet_iff.mp (isIPSet_of_notMem_hindmanIdeal hp) with ⟨D, hDinf, hDsub⟩
    refine ⟨D, hDinf, p, tendstoIP_iff.mpr fun U hU ↦ ⟨0, fun n hn ↦ ?_⟩⟩
    have hxn : x n = p :=
      Set.mem_singleton_iff.mp (hDsub (finiteSums_mono Set.sdiff_subset hn))
    rw [hxn]
    exact mem_of_mem_nhds hU
  · push Not at hex
    by_cases hNat : x ⁻¹' Set.range KatetovSpace.nat ∉ hindmanIdeal
    · exact isHindmanSpace_katetovSpace_nat K hex hNat
    · push Not at hNat
      have hnonNat : x ⁻¹' (Set.range KatetovSpace.nat)ᶜ ∉ hindmanIdeal := by
        intro hmem
        have huniv : (Set.univ : Set ℕ) ∈ hindmanIdeal := by
          have hEq : (Set.univ : Set ℕ) =
              x ⁻¹' Set.range KatetovSpace.nat ∪ x ⁻¹' (Set.range KatetovSpace.nat)ᶜ := by
            ext n
            simp only [Set.mem_univ, Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, true_iff]
            exact Classical.em _
          rw [hEq]
          exact hindmanIdeal.sup_mem hNat hmem
        exact univ_notMem huniv
      exact isHindmanSpace_katetovSpace_nonNat K hex hnonNat

private lemma KatetovTree.exists_infinite_subset_sdiff_tailImage_finite {I : Order.Ideal (Set ℕ)}
    (K : KatetovTree I) {B : Set ℕ} (hB_inf : B.Infinite) :
    ∃ (γ : K.nodes) (C : Set ℕ), C.Infinite ∧ C ⊆ B ∧
      ∀ k : ℕ, (C \ K.tailImage γ.1 k).Finite := by
  classical
  let g : ℕ → ℕ := Nat.nth (· ∈ B)
  have hg_inj : Function.Injective g := Nat.nth_injective hB_inf
  have hg_range : Set.range g = B := Nat.range_nth_of_infinite hB_inf
  have hg_fib : ∀ r : ℕ, (Set.univ : Set ℕ) ∩ g ⁻¹' {r} ∈ hindmanIdeal := by
    intro r
    refine finite_mem (Set.Subsingleton.finite fun m₁ hm₁ m₂ hm₂ ↦ ?_)
    exact hg_inj (hm₁.2.trans hm₂.2.symm)
  obtain ⟨α, hα_eq⟩ := K.enum_surj ⟨Set.univ, isIPSet_univ, g, hg_fib⟩
  have htailB : ∀ {k m : ℕ}, m ∈ K.tailImage α k → m ∈ B := by
    rintro k m ⟨r, -, rfl⟩
    rw [congrArg KatetovPair.f hα_eq, ← hg_range]
    exact ⟨r, rfl⟩
  have hex_γ : ∃ γ : K.nodes, ∀ k : ℕ, (B ∩ K.tailImage γ.1 k).Infinite := by
    by_cases hα : α ∈ K.nodes
    · exact ⟨⟨α, hα⟩, fun k ↦ (K.tailImage_infinite α k).mono fun m hm ↦ ⟨htailB hm, hm⟩⟩
    · obtain ⟨β, -, hsub⟩ := K.exists_lt_mem_nodes_of_notMem hα
      exact ⟨β, fun k ↦ let ⟨n, hn⟩ := hsub k
        (K.tailImage_infinite α n).mono fun m hm ↦ ⟨htailB hm, (hn hm).1⟩⟩
  obtain ⟨γ, hγ_inf⟩ := hex_γ
  have hstep : ∀ (k : ℕ) (P : Finset ℕ), ((B ∩ K.tailImage γ.1 k) \ SetLike.coe P).Nonempty :=
    fun k P ↦ ((hγ_inf k).sdiff P.finite_toSet).nonempty
  let pick : ℕ → Finset ℕ → ℕ := fun k P ↦ (hstep k P).choose
  let pref : ℕ → Finset ℕ := Nat.rec ∅ fun k P ↦ insert (pick k P) P
  let c : ℕ → ℕ := fun k ↦ pick k (pref k)
  have hpref_eq : ∀ k : ℕ, pref k = (Finset.range k).image c := fun k ↦ by
    induction k <;> simp [pref, c, Finset.range_add_one, *]
  have hc_spec : ∀ k : ℕ, c k ∈ (B ∩ K.tailImage γ.1 k) \ SetLike.coe (pref k) :=
    fun k ↦ (hstep k (pref k)).choose_spec
  have hc_inj : Function.Injective c := by
    have hlt_ne : ∀ {i j : ℕ}, i < j → c i ≠ c j := fun {i j} hij heq ↦
      (hc_spec j).2 (heq ▸ hpref_eq j ▸ Finset.mem_image_of_mem c (Finset.mem_range.mpr hij))
    intro i j hij; rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hlt_ne h)
    · rfl
    · exact absurd hij.symm (hlt_ne h)
  refine ⟨γ, Set.range c, Set.infinite_range_of_injective hc_inj, ?_, fun k ↦ ?_⟩
  · rintro _ ⟨j, rfl⟩; exact (hc_spec j).1.1
  · refine ((Finset.range k).image c).finite_toSet.subset ?_
    rintro _ ⟨⟨j, rfl⟩, hnot_tail⟩
    have hjk : j < k := Classical.byContradiction fun hge ↦
      hnot_tail (K.tailImage_antitone γ.1 (Nat.le_of_not_lt hge) (hc_spec j).1.2)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem c (Finset.mem_range.mpr hjk))

private lemma not_isIdealSpace_katetovSpace {I : Order.Ideal (Set ℕ)} [IsFreeIdeal I]
    (K : KatetovTree I) : ¬ IsIdealSpace I (KatetovSpace K) := by
  rw [isIdealSpace_iff]
  rintro hIdeal
  obtain ⟨B, hBI, p, hp⟩ := hIdeal KatetovSpace.nat
  have hB_inf : B.Infinite := infinite_of_notMem hBI
  rw [tendsto_atTop_inf_principal_iff_isOpen_finite] at hp
  cases p with
  | nat n =>
    have hfin := hp {.nat n} (isOpen_singleton_nat K n) rfl
    refine (hB_inf.sdiff (Set.finite_singleton n)) (hfin.subset fun m ⟨hmB, hmn⟩ ↦ ⟨hmB, ?_⟩)
    intro hmem; cases Set.mem_singleton_iff.mp hmem; exact hmn rfl
  | node α =>
    have hfin := hp (K.basicNode α 0) (isOpen_basicNode K α 0) (Or.inl rfl)
    have hdiff_notMem : B \ K.tailImage α.1 0 ∉ I := fun hmem ↦
      hBI (I.lower (fun m hmB ↦ by
        by_cases hm_tail : m ∈ K.tailImage α.1 0
        · exact Or.inr (K.tailImage_zero α.1 ▸ hm_tail)
        · exact Or.inl ⟨hmB, hm_tail⟩) (I.sup_mem hmem (K.image_finiteSums_mem α.1)))
    refine infinite_of_notMem hdiff_notMem (hfin.subset fun m ⟨hmB, hm_not⟩ ↦ ⟨hmB, ?_⟩)
    rintro (h1 | ⟨r, ⟨hr_tail, -⟩, heq⟩)
    · cases h1
    · cases heq; exact hm_not hr_tail
  | infty =>
    obtain ⟨γ, C, hC_inf, hCB, hC_fin⟩ := K.exists_infinite_subset_sdiff_tailImage_finite hB_inf
    obtain ⟨U, hUo, hinfU, -, hC_disj⟩ := K.exists_basicInfty_avoiding_of_sdiff_finite γ hC_fin
    exact hC_inf ((hp U hUo hinfU).subset fun m hmC ↦ ⟨hCB hmC, hC_disj m hmC⟩)

private lemma not_tendsto_node_and_infty {I : Order.Ideal (Set ℕ)} (K : KatetovTree I)
    {x : ℕ → KatetovSpace K} (γ : K.nodes)
    (hγ : Filter.Tendsto x Filter.atTop (nhds (.node γ)))
    (hinf : Filter.Tendsto x Filter.atTop (nhds .infty)) : False := by
  let C : Set ℕ := {m : ℕ | ∃ n : ℕ, x n = .nat m}
  have hC_fin : ∀ k : ℕ, (C \ K.tailImage γ.1 k).Finite := by
    intro k
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      (hγ.eventually ((mem_nhds_node_iff K γ).mpr ⟨k, Set.Subset.rfl⟩))
    let extractNat : ℕ → ℕ := fun n ↦ match x n with | .nat m => m | _ => 0
    refine ((Finset.range N).image extractNat).finite_toSet.subset ?_
    rintro m ⟨⟨n, hxn⟩, hm_not⟩
    have hn_lt : n < N := by
      by_contra hge
      rcases hN n (Nat.le_of_not_lt hge) with hnode | ⟨r, ⟨hr_tail, -⟩, heq⟩
      · rw [hxn] at hnode; cases hnode
      · rw [hxn] at heq; cases heq; exact hm_not hr_tail
    have hex : extractNat n = m := by simp [extractNat, hxn]
    exact Finset.mem_coe.mpr
      (hex ▸ Finset.mem_image_of_mem extractNat (Finset.mem_range.mpr hn_lt))
  obtain ⟨U, hUo, hinfU, hγ_notU, hC_notU⟩ := K.exists_basicInfty_avoiding_of_sdiff_finite γ hC_fin
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (hγ.eventually ((isOpen_basicNode K γ 0).mem_nhds (Or.inl rfl)))
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hinf.eventually (hUo.mem_nhds hinfU))
  let n := max N₁ N₂
  have hxU : x n ∈ U := hN₂ n (le_max_right N₁ N₂)
  rcases hN₁ n (le_max_left N₁ N₂) with hnode | ⟨m, -, heq⟩
  · exact hγ_notU (hnode ▸ hxU)
  · exact hC_notU m ⟨n, heq.symm⟩ (heq.symm ▸ hxU)

private lemma hasUniqueSeqLimits_katetovSpace {I : Order.Ideal (Set ℕ)} (K : KatetovTree I) :
    HasUniqueSeqLimits (KatetovSpace K) := by
  let _ : T1Space (KatetovSpace K) := t1Space_katetovSpace K
  rw [hasUniqueSeqLimits_iff]
  intro x p q hp hq
  by_contra hne
  have hnat_false : ∀ (r : ℕ) (z : KatetovSpace K),
      .nat r ≠ z → Filter.Tendsto x Filter.atTop (nhds (.nat r)) →
        Filter.Tendsto x Filter.atTop (nhds z) → False := by
    intro r z hrz hr hz
    obtain ⟨V, hVo, hzV, hr_notV⟩ := (t1Space_iff_exists_open.mp ‹_›) hrz.symm
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      (hr.eventually ((isOpen_singleton_nat K r).mem_nhds rfl))
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hz.eventually (hVo.mem_nhds hzV))
    exact hr_notV (hN₁ _ (le_max_left N₁ N₂) ▸ hN₂ _ (le_max_right N₁ N₂))
  cases p with
  | nat r => exact hnat_false r q hne hp hq
  | node α =>
    cases q with
    | nat r => exact hnat_false r (.node α) (Ne.symm hne) hq hp
    | node β =>
      obtain ⟨k, hdisj⟩ := K.disjoint_tailImage_of_ne fun h ↦ hne (congrArg KatetovSpace.node h)
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
        (hp.eventually ((isOpen_basicNode K α k).mem_nhds (Or.inl rfl)))
      obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
        (hq.eventually ((isOpen_basicNode K β k).mem_nhds (Or.inl rfl)))
      let n := max N₁ N₂
      rcases hN₁ n (le_max_left N₁ N₂) with h1 | ⟨m₁, ⟨hm₁, -⟩, heq₁⟩
      · rcases hN₂ n (le_max_right N₁ N₂) with h2 | ⟨m₂, -, heq₂⟩
        · exact hne (h1.symm.trans h2)
        · rw [h1] at heq₂; cases heq₂
      · rcases hN₂ n (le_max_right N₁ N₂) with h2 | ⟨m₂, ⟨hm₂, -⟩, heq₂⟩
        · rw [h2] at heq₁; cases heq₁
        · rw [← heq₁] at heq₂; cases heq₂; exact Set.disjoint_left.mp hdisj hm₁ hm₂
    | infty => exact not_tendsto_node_and_infty K α hp hq
  | infty =>
    cases q with
    | nat r => exact hnat_false r .infty (Ne.symm hne) hq hp
    | node β => exact not_tendsto_node_and_infty K β hq hp
    | infty => exact hne rfl

end KatetovConstruction

/-! ### 5. Main construction theorem and $F_\sigma$ Katětov equivalence corollaries -/

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), for every free ideal `I` on
`ℕ` that does not lie below the Hindman ideal `hindmanIdeal` in the Katětov preorder
(`¬ IsKatetovLE I hindmanIdeal`), there exists a `T₁` separable Hindman topological
space `X : Type` that is not an `I`-space and has both unique sequential limits and unique
IP-limits. -/
theorem exists_t1Space_separableSpace_isHindmanSpace_not_isIdealSpace
    (hCH : Cardinal.ContinuumHypothesis) {I : Order.Ideal (Set ℕ)} [IsFreeIdeal I]
    (hKat : ¬ IsKatetovLE I hindmanIdeal) :
    ∃ (X : Type) (inst : TopologicalSpace X),
      T1Space X ∧ TopologicalSpace.SeparableSpace X ∧ @IsHindmanSpace X inst ∧
        ¬ IsIdealSpace I X ∧ HasUniqueSeqLimits X ∧ HasUniqueIPLimits X := by
  obtain ⟨K⟩ := nonempty_katetovTree hCH hKat
  have hSeq : HasUniqueSeqLimits (KatetovSpace K) := hasUniqueSeqLimits_katetovSpace K
  exact ⟨KatetovSpace K, inferInstance, t1Space_katetovSpace K, separableSpace_katetovSpace K,
    isHindmanSpace_katetovSpace K, not_isIdealSpace_katetovSpace K, hSeq,
    (hasUniqueSeqLimits_iff_hasUniqueIPLimits (KatetovSpace K)).mp hSeq⟩

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), for every free ideal `I` on
`ℕ` satisfying `¬ IsKatetovLE I hindmanIdeal`, there exists a Hindman topological space
`X : Type` that is not an `I`-space. -/
theorem exists_isHindmanSpace_not_isIdealSpace
    (hCH : Cardinal.ContinuumHypothesis) {I : Order.Ideal (Set ℕ)} [IsFreeIdeal I]
    (hKat : ¬ IsKatetovLE I hindmanIdeal) :
    ∃ (X : Type) (inst : TopologicalSpace X), @IsHindmanSpace X inst ∧ ¬ IsIdealSpace I X := by
  obtain ⟨X, inst, -, -, hH, hnotI, -, -⟩ :=
    exists_t1Space_separableSpace_isHindmanSpace_not_isIdealSpace hCH hKat
  exact ⟨X, inst, hH, hnotI⟩

/-- Object-level ZFC contrapositive for $F_\sigma$ ideals: if `I` is an $F_\sigma$ ideal on `ℕ`
and `X` is a Hindman topological space that is not an `I`-space, then `I` does not lie below
`hindmanIdeal` in the Katětov preorder. Equivalently, in ZFC,
`(∃ X, IsHindmanSpace X ∧ ¬ IsIdealSpace I X) → ¬ IsKatetovLE I hindmanIdeal`,
supporting the metatheoretic consistency direction alongside Shoenfield $\Sigma^1_2$
absoluteness. -/
theorem not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace {I : Order.Ideal (Set ℕ)}
    (hI : IsFSigmaIdeal I) {X : Type*} [TopologicalSpace X] (hH : IsHindmanSpace X)
    (hnotI : ¬ IsIdealSpace I X) : ¬ IsKatetovLE I hindmanIdeal :=
  fun hKat ↦ hnotI (hH.isIdealSpace_of_isFSigmaIdeal hKat hI)

/-- Under `Cardinal.ContinuumHypothesis`, for every free $F_\sigma$ ideal `I` on `ℕ`, there exists
a Hindman topological space `X : Type` that is not an `I`-space if and only if
`¬ IsKatetovLE I hindmanIdeal` (combining the unconditional ZFC implication
`not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace` with
`exists_isHindmanSpace_not_isIdealSpace`, which unconditionally in ZFC yields
`¬ IsKatetovLE I hindmanIdeal → (Cardinal.ContinuumHypothesis → ∃ X, ...)`). -/
theorem exists_isHindmanSpace_not_isIdealSpace_iff_not_isKatetovLE
    (hCH : Cardinal.ContinuumHypothesis) {I : Order.Ideal (Set ℕ)} [IsFreeIdeal I]
    (hI : IsFSigmaIdeal I) :
    (∃ (X : Type) (inst : TopologicalSpace X), @IsHindmanSpace X inst ∧ ¬ IsIdealSpace I X) ↔
      ¬ IsKatetovLE I hindmanIdeal :=
  ⟨fun ⟨_, _, hH, hnotI⟩ ↦ not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace hI hH hnotI,
    exists_isHindmanSpace_not_isIdealSpace hCH⟩

/-- Unconditional ZFC reduction for van der Waerden spaces: if `X` is a Hindman topological space
that is not a van der Waerden space, then `vanDerWaerdenIdeal` does not lie below
`hindmanIdeal` in the Katětov preorder. -/
theorem not_isKatetovLE_vanDerWaerdenIdeal_of_isHindmanSpace {X : Type*} [TopologicalSpace X]
    (hH : IsHindmanSpace X) (hnotW : ¬ IsVanDerWaerdenSpace X) :
    ¬ IsKatetovLE vanDerWaerdenIdeal hindmanIdeal :=
  not_isKatetovLE_of_isHindmanSpace_not_isIdealSpace isFSigmaIdeal_vanDerWaerdenIdeal
    hH ((isVanDerWaerdenSpace_iff_isIdealSpace X).not.mp hnotW)

/-- Under the Continuum Hypothesis (`Cardinal.ContinuumHypothesis`), there exists a Hindman
topological space `X : Type` that is not a van der Waerden space if and only if
`¬ IsKatetovLE vanDerWaerdenIdeal hindmanIdeal`. -/
theorem exists_isHindmanSpace_not_isVanDerWaerdenSpace_iff_not_isKatetovLE
    (hCH : Cardinal.ContinuumHypothesis) :
    (∃ (X : Type) (inst : TopologicalSpace X),
      @IsHindmanSpace X inst ∧ ¬ IsVanDerWaerdenSpace X) ↔
      ¬ IsKatetovLE vanDerWaerdenIdeal hindmanIdeal := by
  simpa only [isVanDerWaerdenSpace_iff_isIdealSpace] using
    exists_isHindmanSpace_not_isIdealSpace_iff_not_isKatetovLE hCH
      isFSigmaIdeal_vanDerWaerdenIdeal

end Papers.arxiv_2308_14396
