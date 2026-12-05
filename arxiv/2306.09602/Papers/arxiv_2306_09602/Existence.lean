module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepak Kapur, Paliath Narendran, "Existence
   and Construction of a Gr\"obner Basis for a Polynomial Ideal", arXiv:2306.09602,
   https://arxiv.org/abs/2306.09602v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.DualNumber
public import Papers.arxiv_2306_09602.MonomialCoeffs

/-!
# Existence and Uniqueness of Gröbner Bases over $R[x_1, \dots, x_n]$

Formalizes Section 5 of Kapur and Narendran (`arXiv:2306.09602`, lines 149–169, Theorems 5.1–5.4)
and Section 2, Definition 2.2 (line 97):

- **Theorems 5.1–5.3** (`constructedGB_finite`, `constructedGB_isWeakPolyGroebnerBasis`,
  `constructedGB_isStrongPolyGroebnerBasis`): the constructed basis `constructedGB` is finite, a
  weak polynomial Gröbner basis of `I`, and a strong polynomial Gröbner basis whenever `R` admits
  strong Gröbner bases.
- **Theorem 5.4** (`existsUnique_canonicalSection5GB`, `unique_canonicalSection5GB`): if `R` is
  Noetherian, `σ` is finite, and every ideal in `R` admits a unique finite canonical strong
  Gröbner basis under `unitRep`, then every ideal in `R[x_1, \dots, x_n]` admits a unique finite
  canonical Section 5 strong Gröbner basis (instantiated on `ℚ[x, y]` and `ℚ[z][x, y]`).
- **Counterexample without coset-uniqueness** (`counterexample_literalStrongGB_no_weakGB`,
  `counterexample_literalStrongGB_fails_theorem53`): over `DualNumber (ZMod 2)` with divisibility
  reduction, every ideal admits a finite literal strong Gröbner basis
  (`IsLiteralStrongGroebnerBasis`), yet `(ε, x + 1)` admits no `IsLiteralStrongPolyGroebnerBasis`
  at all (and in particular `constructedGB` fails `IsLiteralStrongPolyGroebnerBasis` for every
  weak oracle).

## Main declarations

`constructedGB`, `constructedGB_finite`, `constructedGB_isWeakPolyGroebnerBasis`,
`constructedGB_isStrongPolyGroebnerBasis`, `isPolyNormalForm_ideal_iff_of_strongGB`,
`IsMinimalHeadPoly`, `IsCanonicalSection5GB`, `unique_canonicalSection5GB`,
`existsUnique_canonicalSection5GB`, `ReductionSystem.IsLiteralStrongGroebnerBasis`,
`IsLiteralStrongPolyGroebnerBasis`, `counterexample_literalStrongGB_no_weakGB`,
`counterexample_literalStrongGB_fails_theorem53`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section Construction

variable {σ R : Type*} [CommRing R] [IsNoetherianRing R] [Finite σ]
  (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ R))

/-- Finite set of minimal head terms $HT(MinMon(HD(I)))$ (Section 5, line 151). -/
noncomputable def minHeadTermFinset : Finset (σ →₀ ℕ) := (finite_minHeadTerms m I).toFinset

lemma mem_minHeadTermFinset_iff {t : σ →₀ ℕ} :
    t ∈ minHeadTermFinset m I ↔ t ∈ minHeadTerms m I := (finite_minHeadTerms m I).mem_toFinset

/-- Chosen finite generating subset of $D(t, I)$ spanning $(D(t, I))$ in `R`. -/
noncomputable def minCoeffFinset (t : σ →₀ ℕ) : Finset R :=
  (exists_finset_span_eq_minCoeffSet m I t).choose

omit [Finite σ] in
lemma minCoeffFinset_subset (t : σ →₀ ℕ) : (minCoeffFinset m I t : Set R) ⊆ minCoeffSet m I t :=
  (exists_finset_span_eq_minCoeffSet m I t).choose_spec.1

omit [Finite σ] in
lemma span_minCoeffFinset (t : σ →₀ ℕ) :
    Ideal.span (minCoeffFinset m I t : Set R) = Ideal.span (minCoeffSet m I t) :=
  (exists_finset_span_eq_minCoeffSet m I t).choose_spec.2

omit [Finite σ] in
lemma groebner_minCoeffFinset_subset_coeffIdeal {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) (t : σ →₀ ℕ) :
    (oracle.groebner (minCoeffFinset m I t) : Set R) ⊆ (coeffIdeal m I t : Set R) := fun _ hg ↦
  Ideal.span_le.2 (minCoeffSet_subset_coeffIdeal m I t) <|
    (span_minCoeffFinset m I t) ▸ (oracle.isWeakGroebnerBasis (minCoeffFinset m I t)).1 hg

omit [Finite σ] in
lemma exists_witnessPoly_of_mem_groebner {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) {t : σ →₀ ℕ} {g : R}
    (hg : g ∈ oracle.groebner (minCoeffFinset m I t)) (hg0 : g ≠ 0) :
    ∃ p : MvPolynomial σ R, p ∈ I ∧ p ≠ 0 ∧ ht m p = t ∧ hc m p = g := by
  rcases groebner_minCoeffFinset_subset_coeffIdeal m I oracle t hg with rfl | ⟨_, p, hp⟩
  · exact False.elim (hg0 rfl)
  · exact ⟨p, hp⟩

/-- Witness polynomial in `I` with head monomial `g • t` for `g ∈ Gröbner(D(t, I)) \ {0}`
(Section 5, line 152). -/
noncomputable def witnessPoly {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) (t : σ →₀ ℕ) (g : R) : MvPolynomial σ R := by
  classical
  exact if h : g ∈ oracle.groebner (minCoeffFinset m I t) ∧ g ≠ 0 then
    (exists_witnessPoly_of_mem_groebner m I oracle h.1 h.2).choose else 0

omit [Finite σ] in
lemma witnessPoly_spec {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) {t : σ →₀ ℕ} {g : R}
    (hg : g ∈ oracle.groebner (minCoeffFinset m I t)) (hg0 : g ≠ 0) :
    witnessPoly m I oracle t g ∈ I ∧ witnessPoly m I oracle t g ≠ 0 ∧
      ht m (witnessPoly m I oracle t g) = t ∧ hc m (witnessPoly m I oracle t g) = g := by
  classical
  simp only [witnessPoly, dite_eq_left (⟨hg, hg0⟩ : _ ∧ _)]
  exact (exists_witnessPoly_of_mem_groebner m I oracle hg hg0).choose_spec

/-- The finite Gröbner basis `GB` constructed in Section 5 (lines 150–152) as a `Finset`. -/
noncomputable def constructedGBFinset {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) : Finset (MvPolynomial σ R) := by
  classical
  exact (minHeadTermFinset m I).biUnion fun t ↦
    ((oracle.groebner (minCoeffFinset m I t)).filter (· ≠ 0)).image (witnessPoly m I oracle t)

/-- The Gröbner basis `GB` of `I` constructed in Section 5 (lines 150–152). -/
noncomputable def constructedGB {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) : Set (MvPolynomial σ R) :=
  (constructedGBFinset m I oracle : Set (MvPolynomial σ R))

lemma witnessPoly_mem_constructedGB {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) {t : σ →₀ ℕ}
    (ht_mem : t ∈ minHeadTermFinset m I) {g : R}
    (hg : g ∈ oracle.groebner (minCoeffFinset m I t)) (hg0 : g ≠ 0) :
    witnessPoly m I oracle t g ∈ constructedGB m I oracle := by
  classical
  simp only [constructedGB, constructedGBFinset, Finset.coe_biUnion, Finset.mem_coe,
    Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_filter, exists_prop]
  exact ⟨t, ht_mem, g, ⟨hg, hg0⟩, rfl⟩

lemma constructedGB_subset_ideal {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys) :
    constructedGB m I oracle ⊆ (I : Set (MvPolynomial σ R)) := fun _ hp ↦ by
  classical
  simp only [constructedGB, constructedGBFinset, Finset.coe_biUnion, Finset.mem_coe,
    Finset.coe_image, Set.mem_iUnion, Set.mem_image, Finset.mem_filter, exists_prop] at hp
  rcases hp with ⟨_, _, _, ⟨hg, hg0⟩, rfl⟩; exact (witnessPoly_spec m I oracle hg hg0).1

/-- **Theorem 5.1** (Section 5, line 155): the constructed set `GB` is finite. -/
theorem constructedGB_finite {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys) :
    (constructedGB m I oracle).Finite := (constructedGBFinset m I oracle).finite_toSet

private lemma lift_redSet_coeffIdeal_to_polyRedSet {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) {B : Set (MvPolynomial σ R)}
    (hB_wit : ∀ t ∈ minHeadTermFinset m I,
      ∀ g ∈ oracle.groebner (minCoeffFinset m I t), g ≠ 0 →
        ∃ f ∈ B, f ≠ 0 ∧ ht m f = t ∧ hc m f = g)
    {p : MvPolynomial σ R} {t : σ →₀ ℕ} (htp : t ∈ p.support) {d : R}
    (hred : sys.redSet
      (⋃ t' ∈ (minHeadTermFinset m I).filter (· ≤ t),
        (oracle.groebner (minCoeffFinset m I t') : Set R))
      (p.coeff t) d) :
    ∃ q : MvPolynomial σ R, polyRedSet m sys B p q ∧
      (∀ u : σ →₀ ℕ, t ≺[m] u → q.coeff u = p.coeff u) ∧ ∃ d' : R, q.coeff t = d' := by
  classical
  let s : Finset (σ →₀ ℕ) := (minHeadTermFinset m I).filter (· ≤ t)
  obtain ⟨S₀, hS₀G, hred₀⟩ := hred
  let S : Finset R := S₀.filter (· ≠ 0)
  obtain ⟨d', hredS⟩ := sys.red_trans hred₀ fun b hbS₀ hb0 ↦
    ⟨0, sys.redFinset_zero_of_dvd hb0 (Finset.mem_filter.2 ⟨hbS₀, hb0⟩) dvd_rfl⟩
  have hex_t : ∀ b : S, ∃ t' ∈ s, b.1 ∈ oracle.groebner (minCoeffFinset m I t') := fun b ↦ by
    have hbG := hS₀G (Finset.mem_filter.1 b.2).1
    simpa only [Set.mem_iUnion, Finset.mem_coe, exists_prop] using hbG
  choose t_of ht_of_s hb_grob using hex_t
  choose f_of hf_mem hf_nz hf_ht hf_hc using fun b : S ↦
    hB_wit (t_of b) (Finset.mem_filter.1 (ht_of_s b)).1 b.1 (hb_grob b)
      (Finset.mem_filter.1 b.2).2
  have hf_inj : Function.Injective f_of := fun b₁ b₂ h_eq ↦
    Subtype.ext (by rw [← hf_hc b₁, h_eq, hf_hc b₂])
  let F : Finset (MvPolynomial σ R) := S.attach.image f_of
  have hF_ht : ∀ f ∈ F, ht m f ≤ t := fun f hf ↦ by
    rcases Finset.mem_image.1 hf with ⟨b, _, rfl⟩
    rw [hf_ht b]; exact (Finset.mem_filter.1 (ht_of_s b)).2
  have hF_hc_img : F.image (hc m) = S := by
    ext x; simp only [F, Finset.mem_image, Finset.mem_attach, true_and]
    exact ⟨by rintro ⟨_, ⟨b, rfl⟩, rfl⟩; rw [hf_hc b]; exact b.2,
      fun hxS ↦ ⟨f_of ⟨x, hxS⟩, ⟨⟨x, hxS⟩, rfl⟩, hf_hc ⟨x, hxS⟩⟩⟩
  obtain ⟨a, ha_eq⟩ := (Finsupp.mem_span_iff_linearCombination R (S : Set R) (p.coeff t - d')).1
    (sys.sub_mem_span_of_redFinset hredS)
  choose b_of hb_of using fun f : F ↦ Finset.mem_image.1 f.2 |>.imp fun _ h ↦ h.2
  have hb_left : ∀ b : S,
      b_of ⟨f_of b, Finset.mem_image_of_mem f_of (Finset.mem_attach S b)⟩ = b :=
    fun b ↦ hf_inj (hb_of _)
  let k : F → R := fun f ↦ a ⟨(b_of f).1, Finset.mem_coe.2 (b_of f).2⟩
  have hsum_k : (∑ f : F, k f * hc m f.1) = p.coeff t - d' := by
    have hsum_F : (∑ f : F, k f * hc m f.1) = ∑ x : (S : Set R), a x * x.1 :=
      Fintype.sum_bijective (fun f : F ↦ (⟨(b_of f).1, Finset.mem_coe.2 (b_of f).2⟩ :
          (S : Set R))) ⟨fun f₁ f₂ h ↦ Subtype.ext (by
            have h1 := congrArg f_of (Subtype.ext (Subtype.mk.inj h)); rwa [hb_of f₁,
              hb_of f₂] at h1),
          fun x ↦ ⟨⟨f_of ⟨x.1, Finset.mem_coe.1 x.2⟩, Finset.mem_image_of_mem _
            (Finset.mem_attach S _)⟩, Subtype.ext (congrArg Subtype.val (hb_left _))⟩⟩ _ _
        fun f ↦ by simp only [k, ← hb_of f, hf_hc (b_of f)]
    rw [hsum_F, ← ha_eq, Finsupp.linearCombination_apply, Finsupp.sum_fintype a _ (fun _ ↦ by simp)]
    exact Finset.sum_congr rfl fun _ _ ↦ smul_eq_mul _ _
  refine ⟨p - ∑ f : F, monomial (t - ht m f.1) (k f) * f.1,
    ⟨F, by rintro _ hf; rcases Finset.mem_image.1 hf with ⟨b, _, rfl⟩; exact hf_mem b,
      let ⟨b, hb⟩ := sys.nonempty_of_redFinset hredS
      ⟨f_of ⟨b, hb⟩, Finset.mem_image_of_mem f_of (Finset.mem_attach S ⟨b, hb⟩)⟩,
      fun _ hf ↦ by rcases Finset.mem_image.1 hf with ⟨b, _, rfl⟩; exact hf_nz b,
      t, htp, hF_ht, d', k, hF_hc_img ▸ hredS, by rw [hsum_k]; ring, rfl⟩,
    fun u hu ↦ coeff_eq_of_polyRedFinset_of_gt m hu ⟨k, hF_ht, rfl⟩,
    d', coeff_eq_of_polyRedFinset_at m hF_ht (by rw [hsum_k]; ring) rfl⟩

private lemma isWeakPolyGroebnerBasis_of_witnesses {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) {B : Set (MvPolynomial σ R)}
    (hB_sub : B ⊆ (I : Set (MvPolynomial σ R)))
    (hB_wit : ∀ t ∈ minHeadTermFinset m I,
      ∀ g ∈ oracle.groebner (minCoeffFinset m I t), g ≠ 0 →
        ∃ f ∈ B, f ≠ 0 ∧ ht m f = t ∧ hc m f = g) :
    IsWeakPolyGroebnerBasis m sys B I := by
  have hred0 : ∀ p ∈ I, PolyRedStar m sys B p 0 := fun p hpI ↦ by
    induction p using (wellFounded_polyRed m sys).induction with
    | h p ih =>
      rcases eq_or_ne p 0 with rfl | hp0; · exact .refl
      · have hc0 : hc m p ≠ 0 := (hc_ne_zero_iff m).2 hp0
        have hweak_t := biUnion_groebner_isWeakGroebnerBasis m I oracle (ht m p)
          ((minHeadTermFinset m I).filter (· ≤ ht m p)) (fun _ h ↦ (Finset.mem_filter.1 h).2)
          (fun _ ⟨hm, hl⟩ ↦ Finset.mem_filter.2 ⟨(mem_minHeadTermFinset_iff m I).2 hm, hl⟩)
          (minCoeffFinset m I) (span_minCoeffFinset m I)
        rcases Relation.ReflTransGen.cases_head
            (hweak_t.2.2 (hc m p) (.inr ⟨hc0, p, hpI, hp0, rfl, rfl⟩)) with h0 | ⟨_, hstep_c, _⟩
        · exact False.elim (hc0 h0)
        · obtain ⟨q, hstep_p, _⟩ := lift_redSet_coeffIdeal_to_polyRedSet m I oracle hB_wit
            (ht_mem_support m hp0) hstep_c
          exact .head hstep_p (ih q ⟨B, hstep_p⟩ ((show q = p - (p - q) by ring) ▸ I.sub_mem hpI
            (Ideal.span_le.2 hB_sub (sub_mem_span_of_polyRedSet m sys hstep_p))))
  refine ⟨hB_sub, le_antisymm (Ideal.span_le.2 hB_sub) fun p hpI ↦ ?_, hred0⟩
  simpa only [sub_zero] using sub_mem_span_of_polyRedStar m sys (hred0 p hpI)

private lemma isStrongPolyGroebnerBasis_of_witnesses {sys : ReductionSystem R}
    (oracle : StrongGroebnerOracle sys) {B : Set (MvPolynomial σ R)}
    (hB_sub : B ⊆ (I : Set (MvPolynomial σ R)))
    (hB_wit : ∀ t ∈ minHeadTermFinset m I,
      ∀ g ∈ oracle.groebner (minCoeffFinset m I t), g ≠ 0 →
        ∃ f ∈ B, f ≠ 0 ∧ ht m f = t ∧ hc m f = g) :
    IsStrongPolyGroebnerBasis m sys B I := by
  have hweak := isWeakPolyGroebnerBasis_of_witnesses m I oracle.toWeakGroebnerOracle hB_sub hB_wit
  have hnf_coeff : ∀ {q : MvPolynomial σ R}, IsPolyNormalForm m sys B q →
      ∀ t : σ →₀ ℕ, sys.IsNormalForm
        (⋃ t' ∈ (minHeadTermFinset m I).filter (· ≤ t),
          (oracle.groebner (minCoeffFinset m I t') : Set R))
        (q.coeff t) := fun {q} hqnf t d hred_c ↦ by
    have hct0 : q.coeff t ≠ 0 := by
      rcases hred_c with ⟨S, _, hredS⟩; intro h0; rw [h0] at hredS
      exact sys.not_redFinset_zero S d hredS
    obtain ⟨q', hstep, _⟩ := lift_redSet_coeffIdeal_to_polyRedSet m I oracle.toWeakGroebnerOracle
      hB_wit (MvPolynomial.mem_support_iff.2 hct0) hred_c
    exact hqnf q' hstep
  have hcoset : ∀ p₁ p₂ : MvPolynomial σ R, p₁ - p₂ ∈ I → ∀ q₁ q₂ : MvPolynomial σ R,
        PolyRedStar m sys B p₁ q₁ → IsPolyNormalForm m sys B q₁ →
        PolyRedStar m sys B p₂ q₂ → IsPolyNormalForm m sys B q₂ → q₁ = q₂ := by
    intro p₁ p₂ hp12 q₁ q₂ hpq₁ hq₁nf hpq₂ hq₂nf; by_contra hne
    let h := q₁ - q₂; let t := ht m h
    have hhc0 : hc m h ≠ 0 := (hc_ne_zero_iff m).2 (sub_ne_zero.2 hne)
    have hcoeff_h : h.coeff t = q₁.coeff t - q₂.coeff t := by
      change (q₁ - q₂).coeff t = q₁.coeff t - q₂.coeff t
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    have hstrong_t := biUnion_groebner_isStrongGroebnerBasis m I oracle t
      ((minHeadTermFinset m I).filter (· ≤ t)) (fun _ h' ↦ (Finset.mem_filter.1 h').2)
      (fun _ ⟨hm, hl⟩ ↦ Finset.mem_filter.2 ⟨(mem_minHeadTermFinset_iff m I).2 hm, hl⟩)
      (minCoeffFinset m I) (span_minCoeffFinset m I)
    have heq_coeff := hstrong_t.2.2.2.2 (q₁.coeff t) (q₂.coeff t)
      (by rw [← hcoeff_h, coeff_ht]; exact .inr ⟨hhc0, h,
        (show h = (p₁ - p₂) - (p₁ - q₁) + (p₂ - q₂) by dsimp only [h]; ring) ▸ I.add_mem
          (I.sub_mem hp12 (hweak.2.1 ▸ sub_mem_span_of_polyRedStar m sys hpq₁))
          (hweak.2.1 ▸ sub_mem_span_of_polyRedStar m sys hpq₂),
        sub_ne_zero.2 hne, rfl, rfl⟩)
      (q₁.coeff t) (q₂.coeff t) .refl (hnf_coeff hq₁nf t) .refl (hnf_coeff hq₂nf t)
    apply hhc0; rw [← coeff_ht m, hcoeff_h, heq_coeff, sub_self]
  refine ⟨hweak.1, hweak.2.1, hweak.2.2, fun p ↦ ?_, hcoset⟩
  obtain ⟨q, hpq, hqnf⟩ := exists_polyRedStar_isPolyNormalForm m sys B p
  exact ⟨q, ⟨hpq, hqnf⟩, fun q' ⟨hpq', hq'nf⟩ ↦ hcoset p p (by simp) q' q hpq' hq'nf hpq hqnf⟩

private lemma constructedGB_witnesses {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys) :
    ∀ t ∈ minHeadTermFinset m I,
      ∀ g ∈ oracle.groebner (minCoeffFinset m I t), g ≠ 0 →
        ∃ f ∈ constructedGB m I oracle, f ≠ 0 ∧ ht m f = t ∧ hc m f = g := by
  intro t ht_mem g hg hg0; have hsp := witnessPoly_spec m I oracle hg hg0
  exact ⟨_, witnessPoly_mem_constructedGB m I oracle ht_mem hg hg0, hsp.2⟩

/-- **Theorem 5.2** (Section 5, line 158): every polynomial `p ∈ I` reduces to `0` using `GB`,
and `GB` is a weak Gröbner basis of `I`. -/
theorem constructedGB_isWeakPolyGroebnerBasis {sys : ReductionSystem R}
    (oracle : WeakGroebnerOracle sys) :
    IsWeakPolyGroebnerBasis m sys (constructedGB m I oracle) I :=
  isWeakPolyGroebnerBasis_of_witnesses m I oracle (constructedGB_subset_ideal m I oracle)
    (constructedGB_witnesses m I oracle)

/-- **Theorem 5.3** (Section 5, line 161): if `R` admits strong Gröbner bases, then `GB` is
also a strong Gröbner basis of `I`. -/
theorem constructedGB_isStrongPolyGroebnerBasis {sys : ReductionSystem R}
    (oracle : StrongGroebnerOracle sys) :
    IsStrongPolyGroebnerBasis m sys (constructedGB m I oracle.toWeakGroebnerOracle) I :=
  isStrongPolyGroebnerBasis_of_witnesses m I oracle (constructedGB_subset_ideal m I _)
    (constructedGB_witnesses m I oracle.toWeakGroebnerOracle)

end Construction

section Uniqueness

section BasicDefs

variable {σ R : Type*} [CommRing R]

/-- A polynomial `r` is in normal form with respect to the whole ideal `I` iff it is in normal form
with respect to any strong polynomial Gröbner basis `B` of `I`. -/
theorem isPolyNormalForm_ideal_iff_of_strongGB
    {m : MonomialOrder σ} {sys : ReductionSystem R}
    {B : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)}
    (hB : IsStrongPolyGroebnerBasis m sys B I) (r : MvPolynomial σ R) :
    IsPolyNormalForm m sys (I : Set (MvPolynomial σ R)) r ↔ IsPolyNormalForm m sys B r := by
  refine ⟨fun hrI q hstep ↦ hrI q (polyRedSet_mono m sys hB.1 hstep), fun hrB q hstep ↦ ?_⟩
  obtain ⟨r', hqr', hr'nf⟩ := exists_polyRedStar_isPolyNormalForm m sys B q
  have hrr' : r - r' ∈ I :=
    (show r - r' = (r - q) + (q - r') by ring) ▸ I.add_mem
      (by simpa [Ideal.span_eq] using sub_mem_span_of_polyRedSet m sys hstep)
      (hB.2.1 ▸ sub_mem_span_of_polyRedStar m sys hqr')
  obtain rfl := hB.2.2.2.2 r r' hrr' r r' .refl hrB .refl hr'nf
  let rel : MvPolynomial σ R → MvPolynomial σ R → Prop :=
    fun c x ↦ ∃ S : Set (MvPolynomial σ R), polyRedSet m sys S x c
  have htr : ∀ {x y}, PolyRedStar m sys B x y → x = y ∨ Relation.TransGen rel y x := by
    intro x y hxy; induction hxy with
    | refl => exact .inl rfl
    | tail _ h ih => exact .inr (ih.elim (fun e ↦ e ▸ .single ⟨B, h⟩) (·.head ⟨B, h⟩))
  have := (wellFounded_polyRed m sys).transGen
  exact irrefl r (show Relation.TransGen rel r r by
    rcases htr hqr' with rfl | hp
    · exact .single ⟨_, hstep⟩
    · exact hp.tail ⟨_, hstep⟩)

private lemma support_lt_of_polyRedSet
    {m : MonomialOrder σ} {sys : ReductionSystem R} {B : Set (MvPolynomial σ R)}
    {t : σ →₀ ℕ} {p q : MvPolynomial σ R}
    (hp : ∀ u ∈ p.support, u ≺[m] t) (hpq : polyRedSet m sys B p q) :
    ∀ u ∈ q.support, u ≺[m] t := fun u hu ↦ by
  obtain ⟨_, _, _, _, t₀, ht₀, hle, _, k, _, _, hq⟩ := hpq
  by_contra hnot
  have hcoeff := coeff_eq_of_polyRedFinset_of_gt m (lt_of_lt_of_le (hp t₀ ht₀) (not_lt.1 hnot))
    ⟨k, hle, hq⟩
  exact hnot (hp u (MvPolynomial.mem_support_iff.2 fun hpu0 ↦
    MvPolynomial.mem_support_iff.1 hu (hcoeff.trans hpu0)))

private lemma support_lt_of_polyRedStar
    {m : MonomialOrder σ} {sys : ReductionSystem R} {B : Set (MvPolynomial σ R)}
    {t : σ →₀ ℕ} {p q : MvPolynomial σ R}
    (hp : ∀ u ∈ p.support, u ≺[m] t) (hpq : PolyRedStar m sys B p q) :
    ∀ u ∈ q.support, u ≺[m] t := by
  induction hpq with
  | refl => exact hp
  | tail _ hstep ih => exact support_lt_of_polyRedSet ih hstep

/-- `p` is a minimal polynomial in `I` with head monomial `g • t` (Section 5, line 152, where by
Section 2, line 101 minimal elements are normal forms): `p ∈ I`, `p ≠ 0`, `HT(p) = t`, `HC(p) = g`,
and `Rest(p)` is in normal form with respect to `I`. -/
def IsMinimalHeadPoly (m : MonomialOrder σ) (sys : ReductionSystem R)
    (I : Ideal (MvPolynomial σ R)) (g : R) (t : σ →₀ ℕ) (p : MvPolynomial σ R) : Prop :=
  p ∈ I ∧ p ≠ 0 ∧ ht m p = t ∧ hc m p = g ∧
    IsPolyNormalForm m sys (I : Set (MvPolynomial σ R)) (rest m p)

/-- Unfolding lemma for `IsMinimalHeadPoly`. -/
lemma isMinimalHeadPoly_def (m : MonomialOrder σ) (sys : ReductionSystem R)
    (I : Ideal (MvPolynomial σ R)) (g : R) (t : σ →₀ ℕ) (p : MvPolynomial σ R) :
    IsMinimalHeadPoly m sys I g t p =
      (p ∈ I ∧ p ≠ 0 ∧ ht m p = t ∧ hc m p = g ∧
        IsPolyNormalForm m sys (I : Set (MvPolynomial σ R)) (rest m p)) := rfl

/-- Characterization of `IsMinimalHeadPoly`. -/
lemma isMinimalHeadPoly_iff {m : MonomialOrder σ} {sys : ReductionSystem R}
    {I : Ideal (MvPolynomial σ R)} {g : R} {t : σ →₀ ℕ} {p : MvPolynomial σ R} :
    IsMinimalHeadPoly m sys I g t p ↔
      p ∈ I ∧ p ≠ 0 ∧ ht m p = t ∧ hc m p = g ∧
        IsPolyNormalForm m sys (I : Set (MvPolynomial σ R)) (rest m p) := Iff.rfl

/-- Canonical Section 5 Gröbner basis predicate (Section 5, lines 150–168): for each minimal
head term `t ∈ HT(MinMon(HD(I)))`, `G t` is a canonical strong Gröbner basis of `(D(t, I))` under
`unitRep`, and `B` consists of the minimal head polynomials in `I` with head monomial `g • t` for
`g ∈ G t`. -/
def IsCanonicalSection5GB (m : MonomialOrder σ) (sys : ReductionSystem R)
    (unitRep : R → Prop) (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  ∃ G : (σ →₀ ℕ) → Set R,
    (∀ t ∈ minHeadTerms m I,
      sys.IsCanonicalStrongGroebnerBasis unitRep (G t) (Ideal.span (minCoeffSet m I t))) ∧
    (∀ p, p ∈ B ↔ ∃ t ∈ minHeadTerms m I, ∃ g ∈ G t, IsMinimalHeadPoly m sys I g t p)

/-- Unfolding lemma for `IsCanonicalSection5GB`. -/
lemma isCanonicalSection5GB_def (m : MonomialOrder σ) (sys : ReductionSystem R)
    (unitRep : R → Prop) (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) :
    IsCanonicalSection5GB m sys unitRep B I =
      (∃ G : (σ →₀ ℕ) → Set R,
        (∀ t ∈ minHeadTerms m I,
          sys.IsCanonicalStrongGroebnerBasis unitRep (G t) (Ideal.span (minCoeffSet m I t))) ∧
        (∀ p, p ∈ B ↔ ∃ t ∈ minHeadTerms m I, ∃ g ∈ G t, IsMinimalHeadPoly m sys I g t p)) := rfl

/-- Uniqueness part of **Theorem 5.4** (Section 5, lines 165–168): if every ideal over `R` has at
most one canonical strong Gröbner basis under `sys` and `unitRep`, then any two canonical Section 5
Gröbner bases of `I` are equal. -/
theorem unique_canonicalSection5GB (m : MonomialOrder σ) {sys : ReductionSystem R}
    {unitRep : R → Prop}
    (huniq : ∀ (J : Ideal R) (G₁ G₂ : Set R),
      sys.IsCanonicalStrongGroebnerBasis unitRep G₁ J →
      sys.IsCanonicalStrongGroebnerBasis unitRep G₂ J → G₁ = G₂)
    {I : Ideal (MvPolynomial σ R)} {B₁ B₂ : Set (MvPolynomial σ R)}
    (hB₁ : IsCanonicalSection5GB m sys unitRep B₁ I)
    (hB₂ : IsCanonicalSection5GB m sys unitRep B₂ I) :
    B₁ = B₂ := by
  rcases hB₁ with ⟨G₁, hG₁, hmem₁⟩; rcases hB₂ with ⟨G₂, hG₂, hmem₂⟩; ext p
  rw [hmem₁ p, hmem₂ p]
  refine exists_congr fun t ↦ and_congr_right fun ht ↦ ?_
  simp only [huniq (Ideal.span (minCoeffSet m I t)) (G₁ t) (G₂ t) (hG₁ t ht) (hG₂ t ht)]

end BasicDefs

section ExistenceAndUniqueness

/-- **Theorem 5.4** (Section 5, lines 150–168): if `R` is Noetherian, `σ` is finite, and every
ideal over `R` admits a unique finite canonical strong Gröbner basis under `sys` and `unitRep`,
then every ideal `I` over `R[x₁, ..., xₙ]` admits a unique finite canonical Section 5 strong
Gröbner basis for a fixed monomial order `m`. -/
theorem existsUnique_canonicalSection5GB {σ R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite σ] (m : MonomialOrder σ) (sys : ReductionSystem R) (unitRep : R → Prop)
    (hfin : ∀ J : Ideal R, ∃ G : Finset R, sys.IsCanonicalStrongGroebnerBasis unitRep (G : Set R) J)
    (huniq : ∀ (J : Ideal R) (G₁ G₂ : Set R),
      sys.IsCanonicalStrongGroebnerBasis unitRep G₁ J →
      sys.IsCanonicalStrongGroebnerBasis unitRep G₂ J → G₁ = G₂)
    (I : Ideal (MvPolynomial σ R)) :
    ∃! B : Set (MvPolynomial σ R),
      IsCanonicalSection5GB m sys unitRep B I ∧ IsStrongPolyGroebnerBasis m sys B I ∧ B.Finite := by
  classical
  let oracle : StrongGroebnerOracle sys :=
    { groebner := fun S ↦ (hfin (Ideal.span (S : Set R))).choose
      isWeakGroebnerBasis := fun S ↦
        (hfin (Ideal.span (S : Set R))).choose_spec.1.1.isWeakGroebnerBasis
      isStrongGroebnerBasis := fun S ↦ (hfin (Ideal.span (S : Set R))).choose_spec.1.1 }
  let GB₀ : Set (MvPolynomial σ R) := constructedGB m I oracle.toWeakGroebnerOracle
  have hGB₀ : IsStrongPolyGroebnerBasis m sys GB₀ I :=
    constructedGB_isStrongPolyGroebnerBasis m I oracle
  let Gfin (t : σ →₀ ℕ) : Finset R := oracle.groebner (minCoeffFinset m I t)
  have hGfin : ∀ t, sys.IsCanonicalStrongGroebnerBasis unitRep (Gfin t : Set R)
      (Ideal.span (minCoeffSet m I t)) := fun t ↦
    (span_minCoeffFinset m I t) ▸ (hfin (Ideal.span (minCoeffFinset m I t : Set R))).choose_spec
  have hmin_uniq : ∀ {g : R} {t : σ →₀ ℕ} {p₁ p₂ : MvPolynomial σ R},
      IsMinimalHeadPoly m sys I g t p₁ → IsMinimalHeadPoly m sys I g t p₂ → p₁ = p₂ := by
    intro g t p₁ p₂ hp₁ hp₂
    have hhd : hd m p₁ = hd m p₂ := by
      rw [hd_def, hd_def, MonomialOrder.leadingTerm, MonomialOrder.leadingTerm,
        ← ht_def, ← ht_def, ← hc_def, ← hc_def, hp₁.2.2.1, hp₂.2.2.1, hp₁.2.2.2.1, hp₂.2.2.2.1]
    have hrest : rest m p₁ = rest m p₂ := hGB₀.2.2.2.2 (rest m p₁) (rest m p₂)
      ((show rest m p₁ - rest m p₂ = p₁ - p₂ by
          rw [rest_def, rest_def, ← hd_def, ← hd_def, hhd]; ring) ▸ I.sub_mem hp₁.1 hp₂.1)
      (rest m p₁) (rest m p₂) .refl ((isPolyNormalForm_ideal_iff_of_strongGB hGB₀ _).1 hp₁.2.2.2.2)
      .refl ((isPolyNormalForm_ideal_iff_of_strongGB hGB₀ _).1 hp₂.2.2.2.2)
    rw [← hd_add_rest m p₁, ← hd_add_rest m p₂, hhd, hrest]
  have hex_min : ∀ {t : σ →₀ ℕ}, t ∈ minHeadTerms m I → ∀ {g : R}, g ∈ Gfin t →
      ∃ p : MvPolynomial σ R, IsMinimalHeadPoly m sys I g t p := fun {t} _ {g} hg ↦ by
    have hg0 : g ≠ 0 := ((hGfin t).1.2 g hg).1
    obtain ⟨f, hfI, _, htf, hcf⟩ :=
      exists_witnessPoly_of_mem_groebner m I oracle.toWeakGroebnerOracle hg hg0
    obtain ⟨r, hr_star, hr_nf⟩ := exists_polyRedStar_isPolyNormalForm m sys GB₀ (rest m f)
    have hr_supp : ∀ u ∈ r.support, u ≺[m] t :=
      support_lt_of_polyRedStar (fun u hu ↦ htf ▸ rest_support_lt m hu) hr_star
    let p : MvPolynomial σ R := hd m f + r
    have hhd_f : hd m f = monomial t g := by
      rw [hd_def, MonomialOrder.leadingTerm, ← ht_def, ← hc_def, htf, hcf]
    have hp_eq : p = monomial t g + r := by dsimp only [p]; rw [hhd_f]
    have hrt0 : r.coeff t = 0 :=
      by_contra fun hne ↦ lt_irrefl _ (hr_supp t (MvPolynomial.mem_support_iff.2 hne))
    have hp_coeff_t : p.coeff t = g := by
      simp only [hp_eq, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_monomial, ↓reduceIte, hrt0, add_zero]
    have hp0 : p ≠ 0 := fun h0 ↦ hg0 <| by
      have h := congrArg (fun q : MvPolynomial σ R ↦ q.coeff t) h0
      rwa [hp_coeff_t, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h
    have htp : ht m p = t := m.toSyn.injective <| le_antisymm
      (by
        have hmem : ht m p ∈ (monomial t g + r).support := by
          rw [← hp_eq]; exact ht_mem_support m hp0
        rcases Finset.mem_union.1 (MvPolynomial.support_add hmem) with h1 | h2
        · exact le_of_eq (congrArg m.toSyn (Finset.mem_singleton.1
            (MvPolynomial.support_monomial_subset h1)))
        · exact le_of_lt (hr_supp _ h2))
      (le_ht m (MvPolynomial.mem_support_iff.2 (hp_coeff_t ▸ hg0)))
    have hcp : hc m p = g := by rw [← coeff_ht m, htp, hp_coeff_t]
    have hrest_p : rest m p = r := by
      have hhdp : hd m p = hd m f := by
        rw [hd_def, MonomialOrder.leadingTerm, ← ht_def, ← hc_def, htp, hcp, hhd_f]
      rw [rest_def, ← hd_def, hhdp]; dsimp only [p]; ring
    exact ⟨p, (show p = f - (rest m f - r) by
        calc p = (hd m f + rest m f) - (rest m f - r) := by dsimp only [p]; ring
          _ = f - (rest m f - r) := by rw [hd_add_rest]) ▸
        I.sub_mem hfI (hGB₀.2.1 ▸ sub_mem_span_of_polyRedStar m sys hr_star),
      hp0, htp, hcp, hrest_p ▸ (isPolyNormalForm_ideal_iff_of_strongGB hGB₀ r).2 hr_nf⟩
  let minPoly (t : σ →₀ ℕ) (g : R) : MvPolynomial σ R :=
    if h : t ∈ minHeadTerms m I ∧ g ∈ Gfin t then (hex_min h.1 h.2).choose else 0
  have hminPoly_spec : ∀ {t : σ →₀ ℕ} (ht : t ∈ minHeadTerms m I) {g : R} (hg : g ∈ Gfin t),
      IsMinimalHeadPoly m sys I g t (minPoly t g) := fun {t} ht {g} hg ↦ by
    simp only [minPoly, dite_eq_left (⟨ht, hg⟩ : _ ∧ _)]; exact (hex_min ht hg).choose_spec
  let Bfin : Finset (MvPolynomial σ R) :=
    (minHeadTermFinset m I).biUnion fun t ↦ (Gfin t).image (minPoly t)
  let Bstar : Set (MvPolynomial σ R) :=
    {p | ∃ t ∈ minHeadTerms m I, ∃ g ∈ (Gfin t : Set R), IsMinimalHeadPoly m sys I g t p}
  have hBstar_eq_fin : Bstar = (Bfin : Set (MvPolynomial σ R)) := by
    ext p; simp only [Bstar, Set.mem_ofPred_eq, Bfin, Finset.coe_biUnion, Finset.mem_coe,
      Finset.coe_image, Set.mem_iUnion, Set.mem_image, exists_prop]
    exact ⟨fun ⟨t, ht, g, hg, hp⟩ ↦ ⟨t, (mem_minHeadTermFinset_iff m I).2 ht, g, hg,
        hmin_uniq (hminPoly_spec ht hg) hp⟩,
      fun ⟨t, ht, g, hg, hp⟩ ↦ ⟨t, (mem_minHeadTermFinset_iff m I).1 ht, g, hg,
        hp ▸ hminPoly_spec ((mem_minHeadTermFinset_iff m I).1 ht) hg⟩⟩
  have hBstar_can : IsCanonicalSection5GB m sys unitRep Bstar I :=
    ⟨fun t ↦ (Gfin t : Set R), fun t _ ↦ hGfin t, fun _ ↦ Iff.rfl⟩
  have hBstar_strong : IsStrongPolyGroebnerBasis m sys Bstar I :=
    isStrongPolyGroebnerBasis_of_witnesses m I oracle (by rintro p ⟨_, _, _, _, hp⟩; exact hp.1)
      (fun t ht g hg _ ↦ by
        have ht' := (mem_minHeadTermFinset_iff m I).1 ht
        obtain ⟨p, hp⟩ := hex_min ht' hg
        exact ⟨p, ⟨t, ht', g, hg, hp⟩, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩)
  exact ⟨Bstar, ⟨hBstar_can, hBstar_strong, hBstar_eq_fin ▸ Bfin.finite_toSet⟩,
    fun _ hB' ↦ unique_canonicalSection5GB m huniq hB'.1 hBstar_can⟩

/-- Concrete instantiation of Theorem 5.4 over any field `k` with `fieldReductionSystem k` and
normalization `(· = 1)`. -/
theorem existsUnique_canonicalSection5GB_field {σ k : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ k)) :
    ∃! B : Set (MvPolynomial σ k),
      IsCanonicalSection5GB m (fieldReductionSystem k) (· = 1) B I ∧
      IsStrongPolyGroebnerBasis m (fieldReductionSystem k) B I ∧ B.Finite := by
  classical
  refine existsUnique_canonicalSection5GB m (fieldReductionSystem k) (· = 1)
    (fun J ↦ ?_) (fun J G₁ G₂ h₁ h₂ ↦ ?_) I
  · obtain ⟨G, hG, _⟩ := existsUnique_canonical_strongGroebnerBasis_field k J
    have hGfin : G.Finite := (Set.finite_singleton (1 : k)).subset fun b hb ↦ hG.2 b hb
    exact ⟨hGfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hG⟩
  · obtain ⟨G, _, hGuniq⟩ := existsUnique_canonical_strongGroebnerBasis_field k J
    exact (hGuniq G₁ h₁).trans (hGuniq G₂ h₂).symm

/-- Concrete instantiation of Theorem 5.4 over any univariate polynomial ring `Polynomial k` over
a field `k` (a genuine non-field PID) with `polyEuclideanReductionSystem k` and `Polynomial.Monic`
normalization. -/
theorem existsUnique_canonicalSection5GB_poly {σ k : Type*} [Field k] [Finite σ]
    (m : MonomialOrder σ) (I : Ideal (MvPolynomial σ (Polynomial k))) :
    ∃! B : Set (MvPolynomial σ (Polynomial k)),
      IsCanonicalSection5GB m (polyEuclideanReductionSystem k) Polynomial.Monic B I ∧
      IsStrongPolyGroebnerBasis m (polyEuclideanReductionSystem k) B I ∧ B.Finite := by
  classical
  refine existsUnique_canonicalSection5GB m (polyEuclideanReductionSystem k) Polynomial.Monic
    (fun J ↦ ?_) (fun J G₁ G₂ h₁ h₂ ↦ ?_) I
  · obtain ⟨G, hG, _⟩ := existsUnique_canonical_strongGroebnerBasis_poly k J
    have hGfin : G.Finite := by
      obtain ⟨g₀, rfl⟩ := Submodule.IsPrincipal.principal J
      rcases eq_or_ne g₀ 0 with rfl | hg₀0
      · exact (Set.eq_empty_iff_forall_notMem.2 fun b hbG ↦ (hG.1.2 b hbG).1
          (Ideal.mem_bot.1 ((by rw [Ideal.span_singleton_zero] :
            Ideal.span ({(0 : Polynomial k)} : Set (Polynomial k)) = ⊥) ▸ hG.1.1.1 hbG))) ▸
          Set.finite_empty
      · have hex : ∃ d, (polyEuclideanReductionSystem k).redSet G g₀ d :=
          (Relation.ReflTransGen.cases_head (hG.1.1.2.2.1 g₀
            (Ideal.subset_span (Set.mem_singleton g₀)))).elim
            (fun h0 ↦ False.elim (hg₀0 h0)) fun ⟨d, hs, _⟩ ↦ ⟨d, hs⟩
        obtain ⟨_, S, hSG, _, _, b₀, hb₀S, hb₀0, hb₀_deg, _, _⟩ := hex
        have hb₀G : b₀ ∈ G := hSG hb₀S
        obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.1 (hG.1.1.1 hb₀G)
        have hq0 : q ≠ 0 := fun h ↦ hb₀0 (by simp [hq, h])
        let c := q.coeff 0
        have hqC : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero (p := q) (by
          have hmul := Polynomial.natDegree_mul hg₀0 hq0
          have hdeg : b₀.natDegree = g₀.natDegree :=
            le_antisymm hb₀_deg (Polynomial.natDegree_le_of_dvd ⟨q, hq⟩ hb₀0)
          rw [← hq, hdeg] at hmul; omega)
        have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [hqC, h, map_zero])
        have hb₀_dvd : b₀ ∣ g₀ := ⟨Polynomial.C c⁻¹, by
          rw [hq, hqC, mul_assoc, mul_comm (Polynomial.C c) _, ← map_mul,
            inv_mul_cancel₀ hc0, map_one, mul_one]⟩
        refine (Set.finite_singleton b₀).subset fun b hbG ↦ Set.mem_singleton_iff.2
          (by_contra fun hbb₀ ↦ (hG.1.2 b hbG).2 0 <|
            (polyEuclideanReductionSystem k).redSet_zero_of_dvd (hG.1.2 b hbG).1
              ⟨hb₀G, fun h ↦ hbb₀ (Set.mem_singleton_iff.1 h).symm⟩
              (hb₀_dvd.trans (Ideal.mem_span_singleton.1 (hG.1.1.1 hbG))))
    exact ⟨hGfin.toFinset, by simpa only [Set.Finite.coe_toFinset] using hG⟩
  · obtain ⟨G, _, hGuniq⟩ := existsUnique_canonical_strongGroebnerBasis_poly k J
    exact (hGuniq G₁ h₁).trans (hGuniq G₂ h₂).symm

/-- Non-vacuity instantiation of Theorem 5.4 on a bivariate ideal over `ℚ` (`ℚ[x, y]`). -/
theorem existsUnique_canonicalSection5GB_rat_bivariate :
    let I : Ideal (MvPolynomial (Fin 2) ℚ) :=
      Ideal.span {X 0 ^ 2 - C 1, X 0 * X 1 - X 1}
    ∃! B : Set (MvPolynomial (Fin 2) ℚ),
      IsCanonicalSection5GB MonomialOrder.lex (fieldReductionSystem ℚ) (· = 1) B I ∧
      IsStrongPolyGroebnerBasis MonomialOrder.lex (fieldReductionSystem ℚ) B I ∧ B.Finite :=
  existsUnique_canonicalSection5GB_field MonomialOrder.lex _

/-- Non-vacuity instantiation of Theorem 5.4 on a bivariate ideal over `Polynomial ℚ`
(`ℚ[z][x, y]`, a genuine non-field PID). -/
theorem existsUnique_canonicalSection5GB_poly_rat_bivariate :
    let I : Ideal (MvPolynomial (Fin 2) (Polynomial ℚ)) :=
      Ideal.span {C Polynomial.X * X 0, C (Polynomial.X + 1) * X 1}
    ∃! B : Set (MvPolynomial (Fin 2) (Polynomial ℚ)),
      IsCanonicalSection5GB MonomialOrder.lex (polyEuclideanReductionSystem ℚ)
        Polynomial.Monic B I ∧
      IsStrongPolyGroebnerBasis MonomialOrder.lex (polyEuclideanReductionSystem ℚ) B I ∧
      B.Finite :=
  existsUnique_canonicalSection5GB_poly MonomialOrder.lex _

end ExistenceAndUniqueness

end Uniqueness

section LiteralStrongGBCounterexample

/-- Literal reading of Section 2, Definition 2.2 (line 97): weak Gröbner basis with unique normal
forms in `R`, without requiring coset-equivalent elements modulo `I` to share a normal form. -/
def ReductionSystem.IsLiteralStrongGroebnerBasis {R : Type*} [CommRing R]
    (sys : ReductionSystem R) (B : Set R) (I : Ideal R) : Prop :=
  sys.IsWeakGroebnerBasis B I ∧ ∀ a : R, ∃! r : R, sys.RedStar B a r ∧ sys.IsNormalForm B r

/-- Unfolding lemma for `ReductionSystem.IsLiteralStrongGroebnerBasis`. -/
lemma ReductionSystem.isLiteralStrongGroebnerBasis_def {R : Type*} [CommRing R]
    (sys : ReductionSystem R) (B : Set R) (I : Ideal R) :
    sys.IsLiteralStrongGroebnerBasis B I = (sys.IsWeakGroebnerBasis B I ∧
      ∀ a : R, ∃! r : R, sys.RedStar B a r ∧ sys.IsNormalForm B r) := rfl

/-- Literal reading of Section 3, Definition 3.2 (lines 122, 97): weak polynomial Gröbner basis
with unique normal forms, without coset-uniqueness. -/
def IsLiteralStrongPolyGroebnerBasis {σ R : Type*} [CommRing R]
    (m : MonomialOrder σ) (sys : ReductionSystem R)
    (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  IsWeakPolyGroebnerBasis m sys B I ∧ ∀ p : MvPolynomial σ R,
    ∃! q : MvPolynomial σ R, PolyRedStar m sys B p q ∧ IsPolyNormalForm m sys B q

/-- Unfolding lemma for `IsLiteralStrongPolyGroebnerBasis`. -/
lemma isLiteralStrongPolyGroebnerBasis_def {σ R : Type*} [CommRing R]
    (m : MonomialOrder σ) (sys : ReductionSystem R)
    (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) :
    IsLiteralStrongPolyGroebnerBasis m sys B I = (IsWeakPolyGroebnerBasis m sys B I ∧
      ∀ p : MvPolynomial σ R, ∃! q : MvPolynomial σ R,
        PolyRedStar m sys B p q ∧ IsPolyNormalForm m sys B q) := rfl

private lemma divisibility_unique_nf {R : Type*} [CommRing R] (S : Set R) (a : R) :
    ∃! r : R, (divisibilityReductionSystem R).RedStar S a r ∧
      (divisibilityReductionSystem R).IsNormalForm S r := by
  let sys := divisibilityReductionSystem R
  by_cases ha : sys.IsNormalForm S a
  · exact ⟨a, ⟨.refl, ha⟩, fun r ⟨har, _⟩ ↦
      (Relation.ReflTransGen.cases_head har).elim Eq.symm fun ⟨_, h, _⟩ ↦ absurd h (ha _)⟩
  · simp only [ReductionSystem.isNormalForm_iff, not_forall, not_not] at ha
    obtain ⟨c, hc⟩ := ha
    have hc0 : c = 0 := by rcases hc with ⟨_, _, _, _, h, _⟩; exact h
    subst hc0
    refine ⟨0, ⟨.single hc, sys.isNormalForm_zero S⟩, fun r ⟨har, hrnf⟩ ↦ ?_⟩
    induction har with
    | refl => exact absurd hc (hrnf 0)
    | tail _ hstep _ => rcases hstep with ⟨_, _, _, _, rfl, _⟩; rfl

private lemma dualZ2_literal_oracle :
    ∃ oracle : WeakGroebnerOracle (divisibilityReductionSystem (DualNumber (ZMod 2))),
      ∀ B : Finset (DualNumber (ZMod 2)),
        (divisibilityReductionSystem (DualNumber (ZMod 2))).IsLiteralStrongGroebnerBasis
          (oracle.groebner B : Set (DualNumber (ZMod 2)))
          (Ideal.span (B : Set (DualNumber (ZMod 2)))) := by
  classical
  let R := DualNumber (ZMod 2); let sys := divisibilityReductionSystem R
  have heps0 : (DualNumber.eps : R) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg TrivSqZeroExt.snd h)
  let oracle₀ : WeakGroebnerOracle sys :=
    { groebner := fun B ↦ if Ideal.span (B : Set R) = ⊤ then {1}
        else if Ideal.span (B : Set R) = Ideal.span {DualNumber.eps} then {DualNumber.eps} else ∅
      isWeakGroebnerBasis := fun B ↦ by
        rcases DualNumber.ideal_trichotomy (Ideal.span (B : Set R)) with hJ | hJ | hJ <;> rw [hJ]
        · rw [ite_eq_right bot_ne_top, ite_eq_right (show (⊥ : Ideal R) ≠ Ideal.span
            {DualNumber.eps} from fun h ↦ heps0 <| Ideal.mem_bot.1
              (h.symm ▸ Ideal.subset_span (Set.mem_singleton _))), Finset.coe_empty]
          exact sys.isStrongGroebnerBasis_empty_bot.isWeakGroebnerBasis
        · rw [ite_eq_right (DualNumber.isMaximal_span_singleton_eps (K := ZMod 2)).ne_top,
            ite_eq_left rfl, Finset.coe_singleton]
          exact ⟨Ideal.subset_span, rfl, fun _ ha ↦
            sys.redStar_zero_of_dvd (Set.mem_singleton _) (Ideal.mem_span_singleton.1 ha)⟩
        · rw [ite_eq_left rfl, Finset.coe_singleton]
          exact ⟨fun _ _ ↦ trivial, Ideal.span_singleton_one, fun _ _ ↦
            sys.redStar_zero_of_dvd (Set.mem_singleton _) (one_dvd _)⟩ }
  exact ⟨oracle₀, fun B ↦ ⟨oracle₀.isWeakGroebnerBasis B, divisibility_unique_nf _⟩⟩

private lemma no_literalStrongGB_of_dualZ2
    (B : Set (MvPolynomial Unit (DualNumber (ZMod 2))))
    (hlit : IsLiteralStrongPolyGroebnerBasis (MonomialOrder.lex : MonomialOrder Unit)
      (divisibilityReductionSystem (DualNumber (ZMod 2))) B
      (Ideal.span ({MvPolynomial.C DualNumber.eps, MvPolynomial.X () + 1} :
        Set (MvPolynomial Unit (DualNumber (ZMod 2)))))) : False := by
  classical
  let R := DualNumber (ZMod 2); let sys := divisibilityReductionSystem R
  let m : MonomialOrder Unit := MonomialOrder.lex
  let I : Ideal (MvPolynomial Unit R) := Ideal.span {MvPolynomial.C DualNumber.eps, X () + 1}
  have hB_weak : IsWeakPolyGroebnerBasis m sys B I := hlit.1
  have heps0 : (DualNumber.eps : R) ≠ 0 := fun h ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa using congrArg TrivSqZeroExt.snd h)
  let φ : MvPolynomial Unit R →+* ZMod 2 := (MvPolynomial.eval fun _ ↦ (1 : ZMod 2)).comp
    (MvPolynomial.map (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom)
  have hφ_I : ∀ p ∈ I, φ p = 0 := fun p hp ↦ (Ideal.span_le.2 (by
    rintro q (rfl | hq) <;> [skip; rw [Set.mem_singleton_iff.1 hq]] <;>
    · rw [SetLike.mem_coe, RingHom.mem_ker]; simp only [φ, RingHom.comp_apply, map_add, map_one,
        MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval_C, MvPolynomial.eval_X]; decide) :
      I ≤ RingHom.ker φ) hp
  have hzmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x ↦
    (Nat.le_one_iff_eq_zero_or_eq_one.1 (Nat.le_of_lt_succ (ZMod.val_lt x))).imp
      (fun h ↦ by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
      (fun h ↦ by rw [← ZMod.natCast_zmod_val x, h, Nat.cast_one])
  have hdeg0_eq : ∀ {f : MvPolynomial Unit R}, f ∈ B → f ≠ 0 → ht m f = 0 →
      f = MvPolynomial.C DualNumber.eps := fun {f} hfB hf0 htf0 ↦ by
    have hrest0 : rest m f = 0 := MvPolynomial.support_eq_empty.1
      (Finset.eq_empty_iff_forall_notMem.2 fun u hu ↦
        not_lt_of_ge (m.toSyn_monotone bot_le) (htf0 ▸ rest_support_lt m hu))
    have hfc : f = MvPolynomial.C (hc m f) := by
      conv_lhs => rw [← hd_add_rest m f, hrest0, add_zero, hd_def, MonomialOrder.leadingTerm,
        ← ht_def, htf0, ← hc_def]
      rw [MvPolynomial.C_apply]
    have hfst0 : (hc m f).fst = 0 := by
      have h0 := hφ_I f (hB_weak.1 hfB); rw [hfc] at h0
      simp only [φ, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.eval_C] at h0; exact h0
    rw [hfc]; congr 1; exact TrivSqZeroExt.ext hfst0 <| (hzmod2 (hc m f).snd).resolve_left fun hs0 ↦
      (hc_ne_zero_iff m).2 hf0 (TrivSqZeroExt.ext hfst0 hs0)
  have heps_B : MvPolynomial.C (DualNumber.eps : R) ∈ B := by
    rcases Relation.ReflTransGen.cases_head
        (hB_weak.2.2 _ (Ideal.subset_span (Set.mem_insert _ _))) with h0 | ⟨_, hstep, _⟩
    · exact absurd (congrArg (fun p : MvPolynomial Unit R ↦ p.coeff 0) h0) (by simp [heps0])
    · obtain ⟨F, hFB, _, hFnz, t, htsupp, hFht, _, _, ⟨_, _, _, _, hbimg, _⟩, _, _⟩ := hstep
      rw [MvPolynomial.support_C, ite_eq_right heps0, Finset.mem_singleton] at htsupp
      obtain ⟨f₀, hf₀F, _⟩ := Finset.mem_image.1 hbimg
      exact hdeg0_eq (hFB hf₀F) (hFnz f₀ hf₀F)
        (le_bot_iff.1 (by have h := hFht f₀ hf₀F; rw [htsupp] at h; exact h)) ▸ hFB hf₀F
  let x₁ : Unit →₀ ℕ := Finsupp.single () 1
  have hx₁_ne0 : x₁ ≠ 0 := fun h ↦ Nat.one_ne_zero (by simpa [x₁] using DFunLike.congr_fun h ())
  have hx₁_lt : ∀ u : Unit →₀ ℕ, u ≠ 0 → u ≠ x₁ → x₁ ≺[m] u := fun u hu0 hux₁ ↦
    lt_of_le_of_ne (m.toSyn_monotone fun () ↦ by
      simpa [x₁] using Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h ↦ hu0 (Finsupp.ext fun () ↦ h)))
      fun h ↦ hux₁ (m.toSyn.injective h).symm
  let p_x : MvPolynomial Unit R := MvPolynomial.X () + 1
  have hpx_c : ∀ u, p_x.coeff u = (if x₁ = u then 1 else 0) + (if 0 = u then 1 else 0) := fun u ↦ by
    dsimp only [p_x]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X,
      ← MvPolynomial.C_1, MvPolynomial.coeff_C]
  obtain ⟨_, ⟨F, hFB, _, hFnz, t, htsupp, hFht, _, _, ⟨_, _, _, _, hbimg, k, hk⟩, _, _⟩, _⟩ :=
    (Relation.ReflTransGen.cases_head (hB_weak.2.2 p_x
      (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))).resolve_left fun h0 ↦
        (one_ne_zero : (1 : R) ≠ 0) (by
          simpa [hpx_c, hx₁_ne0] using congrArg (fun q ↦ q.coeff 0) h0)
  have hpx_t : p_x.coeff t = 1 ∧ t ≤ x₁ := by
    have hs : t = x₁ ∨ t = 0 := by
      have h := MvPolynomial.support_add htsupp
      rw [MvPolynomial.support_X, ← MvPolynomial.C_1, MvPolynomial.support_C,
        ite_eq_right one_ne_zero, Finset.mem_union, Finset.mem_singleton,
        Finset.mem_singleton] at h
      exact h
    rcases hs with rfl | rfl <;>
      [exact ⟨by simp [hpx_c, hx₁_ne0.symm], le_rfl⟩; exact ⟨by simp [hpx_c, hx₁_ne0], bot_le⟩]
  obtain ⟨f₁, hf₁F, rfl⟩ := Finset.mem_image.1 hbimg
  have hf₁B : f₁ ∈ B := hFB hf₁F
  have hf₁_ne0 : f₁ ≠ 0 := hFnz f₁ hf₁F
  have hf₁_hc1 : (hc m f₁).fst = 1 := (hzmod2 (hc m f₁).fst).resolve_left fun h0 ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) (by
      have h := congrArg TrivSqZeroExt.fst hk
      rw [hpx_t.1, TrivSqZeroExt.fst_one, TrivSqZeroExt.fst_mul, h0, zero_mul] at h; exact h)
  have htf₁ : ht m f₁ = x₁ := by
    have hne0 : ht m f₁ ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) <| by
      have h := congrArg (fun p ↦ (hc m p).fst) (hdeg0_eq hf₁B hf₁_ne0 h0)
      rw [hf₁_hc1, show (hc m (MvPolynomial.C (DualNumber.eps : R))).fst = 0 by
        simp [hc_def, DualNumber.fst_eps]] at h; exact h
    by_contra hnex₁; exact absurd (m.toSyn_monotone ((hFht f₁ hf₁F).trans hpx_t.2))
      (not_le_of_gt (hx₁_lt _ hne0 hnex₁))
  have hf₁_eq : f₁ = MvPolynomial.C (f₁.coeff 0) + MvPolynomial.monomial x₁ (hc m f₁) := by
    apply MvPolynomial.ext; intro u; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.coeff_C, MvPolynomial.coeff_monomial]
    rcases eq_or_ne u 0 with rfl | hu0; · simp [hx₁_ne0]
    · rcases eq_or_ne u x₁ with rfl | hux₁
      · rw [ite_eq_right hx₁_ne0.symm, ite_eq_left rfl, zero_add, ← htf₁, coeff_ht]
      · simp [coeff_eq_zero_of_gt_ht m (htf₁ ▸ hx₁_lt u hu0 hux₁), hu0.symm, hux₁.symm]
  have hf₁_c01 : (f₁.coeff 0).fst = 1 := (hzmod2 (f₁.coeff 0).fst).resolve_left fun h0' ↦
    (one_ne_zero : (1 : ZMod 2) ≠ 0) <| by
      have h0 := hφ_I f₁ (hB_weak.1 hf₁B); rw [hf₁_eq, ← MvPolynomial.C_mul_X_eq_monomial] at h0
      simp only [φ, map_add, map_mul, RingHom.comp_apply, MvPolynomial.map_C, MvPolynomial.map_X,
        MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at h0
      change (f₁.coeff 0).fst + (hc m f₁).fst = 0 at h0; simp [h0', hf₁_hc1] at h0
  let p₀ : MvPolynomial Unit R := MvPolynomial.C DualNumber.eps * MvPolynomial.X () + 1
  have hp₀_c : p₀.coeff x₁ = DualNumber.eps := by
    dsimp only [p₀]; rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      MvPolynomial.C_mul_X_eq_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl,
      ← MvPolynomial.C_1, MvPolynomial.coeff_C, ite_eq_right hx₁_ne0.symm, add_zero]
  have heps_mul : ∀ u : R, u.fst = 1 → DualNumber.eps * u = DualNumber.eps := fun u hu ↦
    TrivSqZeroExt.ext (by
      change (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)) (DualNumber.eps * u) = _
      rw [map_mul]; exact zero_mul _)
      (by rw [DualNumber.snd_mul, DualNumber.fst_eps, DualNumber.snd_eps, hu]; ring)
  have hstep_p₀ : ∀ {g} (d : R) {q}, g ∈ B → g ≠ 0 → ht m g ≤ x₁ → hc m g * d = DualNumber.eps →
      q = p₀ - MvPolynomial.monomial (x₁ - ht m g) d * g → PolyRedStar m sys B p₀ q :=
    fun {g} d {q} hgB hg0 htg hmul hq ↦ .single ⟨{g}, Finset.coe_singleton g ▸
      Set.singleton_subset_iff.2 hgB, Finset.singleton_nonempty g, by simp [hg0], x₁,
      MvPolynomial.mem_support_iff.2 (hp₀_c ▸ heps0), by simp [htg], 0, fun _ ↦ d,
      by rw [Finset.image_singleton, hp₀_c]; exact ⟨Finset.singleton_nonempty _, heps0, rfl,
        hc m g, Finset.mem_singleton_self _, ⟨d, hmul.symm⟩⟩,
      by simp [hp₀_c, hmul, mul_comm d], by simp [hq]⟩
  have hred₁ : PolyRedStar m sys B p₀ 1 :=
    hstep_p₀ 1 heps_B (by simp [heps0]) (by simp [ht_def]) (by simp [hc_def]) <| by
      rw [ht_def, MonomialOrder.degree_C, tsub_zero, mul_comm, MvPolynomial.C_mul_monomial,
        mul_one]; dsimp only [p₀, x₁]; rw [← MvPolynomial.C_mul_X_eq_monomial]; ring
  have hred₂ : PolyRedStar m sys B p₀ (1 + MvPolynomial.C DualNumber.eps) := by
    have hme : hc m f₁ * DualNumber.eps = DualNumber.eps :=
      (mul_comm _ _).trans (heps_mul _ hf₁_hc1)
    refine hstep_p₀ DualNumber.eps hf₁B ((hc_ne_zero_iff m).1 fun h ↦
      (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [h] using hf₁_hc1.symm)) (le_of_eq htf₁) hme ?_
    have hneg : -(DualNumber.eps : R) = DualNumber.eps := by apply TrivSqZeroExt.ext <;> simp
    rw [htf₁, tsub_self, ← MvPolynomial.C_apply, hf₁_eq, mul_add, ← map_mul,
      heps_mul _ hf₁_c01, MvPolynomial.C_mul_monomial, mul_comm DualNumber.eps (hc m f₁), hme,
      ← MvPolynomial.C_mul_X_eq_monomial]
    nth_rw 1 [← hneg]; rw [map_neg]; dsimp only [p₀]; ring
  have hnf_C : ∀ u : R, u.fst = 1 → IsPolyNormalForm m sys B (MvPolynomial.C u) := by
    intro u hu _ ⟨F, hFB, _, hFnz, t, htsupp, hFht, _, _, ⟨_, _, _, _, hbimg, hdvd⟩, _, _⟩
    have hu0 : u ≠ 0 := fun h ↦ (one_ne_zero : (1 : ZMod 2) ≠ 0) (by simpa [h] using hu.symm)
    rw [MvPolynomial.support_C, ite_eq_right hu0, Finset.mem_singleton] at htsupp; subst htsupp
    obtain ⟨f, hfF, rfl⟩ := Finset.mem_image.1 hbimg
    rw [MvPolynomial.coeff_C, ite_eq_left rfl,
      hdeg0_eq (hFB hfF) (hFnz f hfF) (le_bot_iff.1 (hFht f hfF)),
      show hc m (MvPolynomial.C (DualNumber.eps : R)) = DualNumber.eps by simp [hc_def],
      ← DualNumber.fst_eq_zero_iff_eps_dvd, hu] at hdvd; exact one_ne_zero hdvd
  obtain ⟨_, _, hq_uniq⟩ := hlit.2 p₀
  have h1 := hq_uniq 1 ⟨hred₁, by simpa only [MvPolynomial.C_1] using hnf_C 1 rfl⟩
  have h1e := hq_uniq (1 + MvPolynomial.C DualNumber.eps) ⟨hred₂, by
    have h := hnf_C (1 + DualNumber.eps)
      (by rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_one, DualNumber.fst_eps, add_zero])
    rwa [map_add, MvPolynomial.C_1] at h⟩
  have h0 := congrArg (fun p ↦ p.coeff 0) (add_eq_left.1 (h1e.trans h1.symm))
  rw [MvPolynomial.coeff_C, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
  exact heps0 h0

/-- Stronger form of the counterexample without coset-uniqueness: over `DualNumber (ZMod 2)` with
divisibility reduction, the ideal `I = (ε, x + 1)` admits **no** literal strong Gröbner basis
`B` at all (`ε * x + 1` reduces to two distinct normal forms `1` and `1 + ε`). -/
theorem counterexample_literalStrongGB_no_weakGB :
    ¬ ∃ B : Set (MvPolynomial Unit (DualNumber (ZMod 2))),
      IsLiteralStrongPolyGroebnerBasis (MonomialOrder.lex : MonomialOrder Unit)
        (divisibilityReductionSystem (DualNumber (ZMod 2))) B
        (Ideal.span ({MvPolynomial.C DualNumber.eps, MvPolynomial.X () + 1} :
          Set (MvPolynomial Unit (DualNumber (ZMod 2))))) :=
  fun ⟨B, hlit⟩ ↦ no_literalStrongGB_of_dualZ2 B hlit

/-- Counterexample showing why coset-uniqueness in `IsStrongGroebnerBasis` is essential for
Theorem 5.3: over `DualNumber (ZMod 2)` with divisibility reduction, every ideal admits a finite
literal strong Gröbner basis, yet for `I = (ε, x + 1)`, `constructedGB m I oracle` fails literal
unique normal forms for every weak oracle (`ε * x + 1` reduces to both `1` and `1 + ε`). -/
theorem counterexample_literalStrongGB_fails_theorem53 :
    (∃ oracle : WeakGroebnerOracle (divisibilityReductionSystem (DualNumber (ZMod 2))),
      ∀ B : Finset (DualNumber (ZMod 2)),
        (divisibilityReductionSystem (DualNumber (ZMod 2))).IsLiteralStrongGroebnerBasis
          (oracle.groebner B : Set (DualNumber (ZMod 2)))
          (Ideal.span (B : Set (DualNumber (ZMod 2))))) ∧
    (∀ oracle : WeakGroebnerOracle (divisibilityReductionSystem (DualNumber (ZMod 2))),
      ¬ IsLiteralStrongPolyGroebnerBasis (MonomialOrder.lex : MonomialOrder Unit)
          (divisibilityReductionSystem (DualNumber (ZMod 2)))
          (constructedGB (MonomialOrder.lex : MonomialOrder Unit)
            (Ideal.span ({MvPolynomial.C DualNumber.eps, MvPolynomial.X () + 1} :
              Set (MvPolynomial Unit (DualNumber (ZMod 2))))) oracle)
          (Ideal.span ({MvPolynomial.C DualNumber.eps, MvPolynomial.X () + 1} :
            Set (MvPolynomial Unit (DualNumber (ZMod 2)))))) :=
  ⟨dualZ2_literal_oracle, fun _ hlit ↦ no_literalStrongGB_of_dualZ2 _ hlit⟩

end LiteralStrongGBCounterexample

end Papers.arxiv_2306_09602
