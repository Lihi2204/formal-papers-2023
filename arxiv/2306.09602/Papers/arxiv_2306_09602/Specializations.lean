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

public import Mathlib.RingTheory.Int.Basic
public import Papers.arxiv_2306_09602.PIDSyzygies

/-!
# Pairwise Critical-Pair Reduction and Algebraic Specializations

Formalizes the pairwise critical-pair reduction theory and its concrete ring instantiations from
Section 7 ("Instances of the Algorithm over Various Structures") of Kapur and Narendran
(`arXiv:2306.09602`):

- **Pairwise Critical Pairs and Valuation Compatibility** (Section 7, lines 206–210):
  - `HasPairGPolyRedStarZero`, `pairMPoly`, `IsPairMPoly`, and
    `mPoly_pairSyzGen_redStar_zero_of_isPairMPoly`: binary G-polynomial and M-polynomial reduction
    conditions, and reduction of `pairSyzGen` M-polynomials from genuine pairwise M-polynomials.
  - `IsValuationCompatible`, `pid_weakPolyGroebnerBasis_of_pairwise`, and
    `allSubsets_criticalPairs_of_pairwise`: over a PID $R$ with a valuation-compatible reduction
    system, pairwise G-polynomial and M-polynomial reduction implies a weak Gröbner basis and
    reduction of all subset critical pairs.
  - `pid_weakPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`,
    `pid_strongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`, and
    `gPoly_and_mPoly_redStar_zero_of_weakPolyGroebnerBasis`: mixed G-polynomial / pairwise
    M-polynomial criteria and the converse reduction property.
- **Concrete Algebraic Specializations** (Section 7, lines 206–210):
  - `pid_divisibility_weakPolyGroebnerBasis_of_pairwise`: divisibility reduction over any PID.
  - `int_euclidean_weakPolyGroebnerBasis_of_pairwise`: Euclidean reduction over `ℤ`.
  - `poly_euclidean_strongPolyGroebnerBasis_of_pairwise`: Euclidean reduction over `Polynomial k`.
  - `field_strongPolyGroebnerBasis_of_pairwise_mPoly`,
    `fieldStrongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`, and
    `field_strongPolyGroebnerBasis_of_pairwise_sPoly`: strong Gröbner bases over fields from
    pairwise M-polynomials or canonical S-polynomials.

## Main declarations

- `Papers.arxiv_2306_09602.HasPairGPolyRedStarZero`, `Papers.arxiv_2306_09602.pairMPoly`,
  `Papers.arxiv_2306_09602.IsPairMPoly`,
  `Papers.arxiv_2306_09602.mPoly_pairSyzGen_redStar_zero_of_isPairMPoly`: pairwise G-polynomial
  and M-polynomial definitions and reduction bridge.
- `Papers.arxiv_2306_09602.IsValuationCompatible`,
  `Papers.arxiv_2306_09602.pid_weakPolyGroebnerBasis_of_pairwise`,
  `Papers.arxiv_2306_09602.allSubsets_criticalPairs_of_pairwise`: PID pairwise critical-pair
  theorems under valuation compatibility.
- `Papers.arxiv_2306_09602.pid_weakPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`,
  `Papers.arxiv_2306_09602.pid_strongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`,
  `Papers.arxiv_2306_09602.gPoly_and_mPoly_redStar_zero_of_weakPolyGroebnerBasis`: general PID
  Gröbner basis criteria and converse.
- `Papers.arxiv_2306_09602.pid_divisibility_weakPolyGroebnerBasis_of_pairwise`,
  `Papers.arxiv_2306_09602.int_euclidean_weakPolyGroebnerBasis_of_pairwise`,
  `Papers.arxiv_2306_09602.poly_euclidean_strongPolyGroebnerBasis_of_pairwise`,
  `Papers.arxiv_2306_09602.field_strongPolyGroebnerBasis_of_pairwise_mPoly`,
  `Papers.arxiv_2306_09602.fieldStrongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly`,
  `Papers.arxiv_2306_09602.field_strongPolyGroebnerBasis_of_pairwise_sPoly`: concrete PID,
  Euclidean-ring, and field instantiations.

## Source correspondence

Corresponds to Section 7 of `main.tex` (lines 204–210).
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section PairwiseCriticalPairs

variable {σ R : Type*} [CommRing R]

/-- Pairwise G-polynomial reduction condition (Section 7, lines 206–210): for every pair of
nonzero `p₁, p₂ ∈ B`, some Bezout combination `u₁ * HC(p₁) + u₂ * HC(p₂) = gcd(HC(p₁), HC(p₂))`
yields a binary G-polynomial at `HT(p₁) ⊔ HT(p₂)` reducing to `0` using `B`. -/
def HasPairGPolyRedStarZero [GCDMonoid R] (m : MonomialOrder σ) (sys : ReductionSystem R)
    (B : Set (MvPolynomial σ R)) : Prop :=
  ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ 0 → p₂ ≠ 0 →
    ∃ u₁ u₂ : R,
      GCDMonoid.gcd (hc m p₁) (hc m p₂) = u₁ * hc m p₁ + u₂ * hc m p₂ ∧
      PolyRedStar m sys B
        (monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₁) u₁ * p₁ +
         monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₂) u₂ * p₂) 0

/-- Binary M-polynomial `(lcm(HC(p₁), HC(p₂))/HC(p₁)) s₁ p₁ - (lcm/HC(p₂)) s₂ p₂`
supported at `HT(p₁) ⊔ HT(p₂)` (Section 7, lines 207–210). -/
noncomputable def pairMPoly [GCDMonoid R] (m : MonomialOrder σ)
    (p₁ p₂ : MvPolynomial σ R) : MvPolynomial σ R :=
  monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₁)
    (Classical.choose (dvd_lcm_left (hc m p₁) (hc m p₂))) * p₁ -
  monomial ((ht m p₁ ⊔ ht m p₂) - ht m p₂)
    (Classical.choose (dvd_lcm_right (hc m p₁) (hc m p₂))) * p₂

/-- `q` is a genuine **pairwise M-polynomial** of `B` (Section 7, lines 207–210). -/
def IsPairMPoly [GCDMonoid R] (m : MonomialOrder σ) (B : Set (MvPolynomial σ R))
    (q : MvPolynomial σ R) : Prop :=
  ∃ p₁ ∈ B, ∃ p₂ ∈ B, p₁ ≠ 0 ∧ p₂ ≠ 0 ∧ q = pairMPoly m p₁ p₂

private lemma pairSyzVec_self_left [GCDMonoid R] (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ R)} {p q : F} (hpq : p ≠ q) :
    pairSyzVec m F p q p = Classical.choose (dvd_lcm_left (hc m p.1) (hc m q.1)) := by
  classical
  change (if p = q then (0 : R) else if p = p then
    Classical.choose (dvd_lcm_left (hc m p.1) (hc m q.1)) else _) = _
  simp [hpq]

private lemma pairSyzVec_self_right [GCDMonoid R] (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ R)} {p q : F} (hpq : p ≠ q) :
    pairSyzVec m F p q q = -(Classical.choose (dvd_lcm_right (hc m p.1) (hc m q.1))) := by
  classical
  change (if p = q then (0 : R) else if q = p then _ else if q = q then
    -(Classical.choose (dvd_lcm_right (hc m p.1) (hc m q.1))) else 0) = _
  simp [hpq, hpq.symm]

private lemma pairSyzVec_of_ne [GCDMonoid R] (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ R)} {p q r : F} (hrp : r ≠ p) (hrq : r ≠ q) :
    pairSyzVec m F p q r = 0 := by
  classical
  change (if p = q then (0 : R) else if r = p then _ else if r = q then _ else 0) = 0
  split_ifs <;> simp_all

/-- If every genuine pairwise M-polynomial `pairMPoly m p₁ p₂` reduces to `0` using `B`, then
every M-polynomial arising from `pairSyzGen m` on any finite `F ⊆ B` also reduces to `0` using
`B` (Section 7, line 209). -/
theorem mPoly_pairSyzGen_redStar_zero_of_isPairMPoly [GCDMonoid R]
    (m : MonomialOrder σ) (sys : ReductionSystem R) {B : Set (MvPolynomial σ R)}
    (hM : ∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) :
    ∀ q : MvPolynomial σ R, IsMPoly m (pairSyzGen m) B q → PolyRedStar m sys B q 0 := by
  classical
  rintro q ⟨F, hFB, hFnz, b, ⟨p₁, p₂, hp₁₂, rfl⟩, rfl⟩
  let t : σ →₀ ℕ := ht m p₁.1 ⊔ ht m p₂.1
  let w : σ →₀ ℕ := lcmTerm m F - t
  have htle : t ≤ lcmTerm m F := sup_le (ht_le_lcmTerm m p₁.2) (ht_le_lcmTerm m p₂.2)
  have hsub : ∀ {p : F} (hle : ht m p.1 ≤ t), w + (t - ht m p.1) = cofactorTerm m F p.1 :=
    fun {p} hle ↦ add_right_cancel (b := ht m p.1) <| by
      rw [add_assoc, tsub_add_cancel_of_le hle, tsub_add_cancel_of_le htle,
        cofactorTerm_add_ht m p.2]
  rw [show (∑ r : F, monomial (cofactorTerm m F r.1) (pairSyzVec m F p₁ p₂ r) * r.1) =
      monomial w 1 * pairMPoly m p₁.1 p₂.1 by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p₁),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hp₁₂.symm, Finset.mem_univ p₂⟩),
      Finset.sum_eq_zero (fun r hr ↦ by
        rw [pairSyzVec_of_ne m (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1
          (Finset.mem_erase.1 hr).1, map_zero, zero_mul]),
      add_zero, pairSyzVec_self_left m hp₁₂, pairSyzVec_self_right m hp₁₂]
    simp only [map_neg, neg_mul, ← sub_eq_add_neg, pairMPoly, mul_sub, ← mul_assoc,
      MvPolynomial.monomial_mul_monomial, one_mul, t, hsub le_sup_left, hsub le_sup_right]]
  simpa using polyRedStar_mul_monomial m sys
    (hM _ ⟨p₁.1, hFB p₁.2, p₂.1, hFB p₂.2, hFnz p₁.1 p₁.2, hFnz p₂.1 p₂.2, rfl⟩) w
end PairwiseCriticalPairs

/-- Valuation compatibility of a reduction system `sys` with a well-founded measure `ν : R → α`:
proper divisors strictly decrease `ν`, and every reduction step uses a nonzero reducer of
`ν`-value at most the target's `ν`-value. -/
def IsValuationCompatible {R α : Type*} [CommRing R] [Preorder α]
    (sys : ReductionSystem R) (ν : R → α) : Prop :=
  (∀ {d a : R}, a ≠ 0 → d ∣ a → ¬ a ∣ d → ν d < ν a) ∧
  (∀ {S : Finset R} {a c : R}, sys.redFinset S a c → ∃ b ∈ S, b ≠ 0 ∧ ν b ≤ ν a)

section PIDGröbnerInstances

variable {σ R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [GCDMonoid R]

private noncomputable def pidSyzGen (m : MonomialOrder σ)
    (F : Finset (MvPolynomial σ R)) : Set (F → R) := by
  classical
  exact if ∀ p ∈ F, p ≠ 0 then pairSyzGen m F
    else (headCoeffSyzygySubmodule m F : Set (F → R))

private lemma span_pidSyzGen_eq (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R)) :
    Submodule.span R (pidSyzGen m F) = headCoeffSyzygySubmodule m F := by
  classical
  dsimp only [pidSyzGen]
  split_ifs with hF <;> [exact span_pairSyzGen_eq_headCoeffSyzygySubmodule m F hF;
    exact Submodule.span_eq _]

omit [IsDomain R] [IsPrincipalIdealRing R] [GCDMonoid R] in
private lemma pair_gPoly_ht_hc (m : MonomialOrder σ) {p₁ p₂ : MvPolynomial σ R}
    {u₁ u₂ g : R} (hg0 : g ≠ 0) (hg : g = u₁ * hc m p₁ + u₂ * hc m p₂) :
    let t := ht m p₁ ⊔ ht m p₂
    let q := monomial (t - ht m p₁) u₁ * p₁ + monomial (t - ht m p₂) u₂ * p₂
    q ≠ 0 ∧ ht m q = t ∧ hc m q = g := by
  classical
  intro t q
  have hcoeff : q.coeff t = g := by
    have hmul : ∀ {p : MvPolynomial σ R} {u : R}, ht m p ≤ t →
        (monomial (t - ht m p) u * p).coeff t = u * p.coeff (ht m p) := fun {p u} hle ↦ by
      have h' := MvPolynomial.coeff_monomial_mul (ht m p) (t - ht m p) u p
      rwa [tsub_add_cancel_of_le hle] at h'
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hmul le_sup_left, hmul le_sup_right,
      coeff_ht, coeff_ht, ← hg]
  have hq0 : q ≠ 0 := fun h0 ↦ hg0 (by simpa [h0] using hcoeff.symm)
  have hterm_le : ∀ {p : MvPolynomial σ R} {u : R} (hle : ht m p ≤ t) {v : σ →₀ ℕ},
      v ∈ (monomial (t - ht m p) u * p).support → v ≼[m] t := fun {p u} hle {v} hv ↦ by
    have hmon : m.degree (monomial (t - ht m p) u) ≤ t - ht m p := by
      rw [m.degree_monomial]; split_ifs <;> [exact zero_le; exact le_rfl]
    exact (m.le_degree hv).trans (m.degree_mul_le.trans (m.toSyn_monotone
      ((add_le_add hmon le_rfl).trans_eq (tsub_add_cancel_of_le hle))))
  have hht : ht m q = t := m.toSyn.injective (le_antisymm
    ((Finset.mem_union.1 (Finsupp.support_add (ht_mem_support m hq0))).elim
      (hterm_le le_sup_left) (hterm_le le_sup_right))
    (le_ht m (MvPolynomial.mem_support_iff.2 (hcoeff ▸ hg0))))
  exact ⟨hq0, hht, by rw [← coeff_ht m, hht, hcoeff]⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma pidSyzGen_eq_pairSyzGen (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)}
    (hF : ∀ p ∈ F, p ≠ 0) : pidSyzGen m F = pairSyzGen m F := by
  classical exact ite_eq_left_iff.2 fun h ↦ False.elim (h hF)

/-- Over a PID `R` with a valuation-compatible reduction system `sys`, if every genuine
**pairwise** G-polynomial and every genuine **pairwise** M-polynomial of `B` reduces to `0` using
`B`, then `B` is a weak Gröbner basis of `(B)` (Section 7, lines 206–210). -/
theorem pid_weakPolyGroebnerBasis_of_pairwise {α : Type*} [Preorder α] [WellFoundedLT α]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (ν : R → α)
    (hν : IsValuationCompatible sys ν) {B : Set (MvPolynomial σ R)}
    (hG : HasPairGPolyRedStarZero m sys B)
    (hM : ∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) :
    IsWeakPolyGroebnerBasis m sys B (Ideal.span B) := by
  classical
  refine weakPolyGroebnerBasis_of_headCoeffRed m sys (span_pidSyzGen_eq m) ?_ ?_
  · intro F hFB hFnz c hc_span hc0
    obtain ⟨p₀, hp₀F⟩ : F.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he, hc0] at hc_span
    let B_le : Set (MvPolynomial σ R) := {p ∈ B | p ≠ 0 ∧ ht m p ≤ lcmTerm m F}
    have hB_le_ne : (ν '' (hc m '' B_le)).Nonempty :=
      ⟨_, ⟨_, ⟨p₀, ⟨hFB hp₀F, hFnz p₀ hp₀F, ht_le_lcmTerm m hp₀F⟩, rfl⟩, rfl⟩⟩
    obtain ⟨_, ⟨_, ⟨p_star, hp_star, rfl⟩, rfl⟩, hp_star_min⟩ := wellFounded_lt.has_min _ hB_le_ne
    have hdvd_all : ∀ p ∈ B_le, hc m p_star ∣ hc m p := fun p hp ↦ by
      by_contra hndvd
      let g := GCDMonoid.gcd (hc m p_star) (hc m p)
      have hgp : g ∣ hc m p_star := gcd_dvd_left _ _
      have hcp_star0 : hc m p_star ≠ 0 := (hc_ne_zero_iff m).2 hp_star.2.1
      obtain ⟨u₁, u₂, hg_eq, hq_red⟩ := hG p_star hp_star.1 p hp.1 hp_star.2.1 hp.2.1
      obtain ⟨hq0, hq_ht, hq_hc⟩ :=
        pair_gPoly_ht_hc m (fun hg ↦ hcp_star0 (zero_dvd_iff.1 (hg ▸ hgp))) hg_eq
      obtain ⟨E, hEB, hEnz, hEle, _, hred_E⟩ :=
        exists_redFinset_hc_of_polyRedStar_zero m sys hq_red hq0
      obtain ⟨ce, hce_mem, _, hce_le⟩ := hν.2 hred_E
      rcases Finset.mem_image.1 hce_mem with ⟨e, heE, rfl⟩
      exact hp_star_min (ν (hc m e)) ⟨hc m e, ⟨e, ⟨hEB heE, hEnz e heE,
          (hEle e heE).trans (hq_ht.trans_le (sup_le hp_star.2.2 hp.2.2))⟩, rfl⟩, rfl⟩
        (lt_of_le_of_lt (hq_hc ▸ hce_le)
          (hν.1 hcp_star0 hgp fun h ↦ hndvd (h.trans (gcd_dvd_right _ _))))
    have hcdvd : hc m p_star ∣ c := Ideal.mem_span_singleton.1 <| Ideal.span_le.2 (fun x hx ↦ by
      rcases Finset.mem_image.1 (Finset.mem_coe.1 hx) with ⟨p, hpF, rfl⟩
      exact Ideal.mem_span_singleton.2 (hdvd_all p ⟨hFB hpF, hFnz p hpF, ht_le_lcmTerm m hpF⟩))
        hc_span
    exact ⟨{p_star}, by simpa using hp_star.1, by simpa using hp_star.2.1,
      by simpa using hp_star.2.2, 0,
      sys.redFinset_zero_of_dvd hc0 (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)) hcdvd⟩
  · rintro q ⟨F, hFB, hFnz, b, hb, rfl⟩; exact mPoly_pairSyzGen_redStar_zero_of_isPairMPoly m sys
      hM _ ⟨F, hFB, hFnz, b, pidSyzGen_eq_pairSyzGen m hFnz ▸ hb, rfl⟩

/-- Over a PID `R` with a valuation-compatible reduction system `sys`, if every genuine pairwise
G-polynomial and M-polynomial of `B` reduces to `0` using `B`, then **every** G-polynomial and
**every** M-polynomial of every finite subset `F ⊆ B` reduces to `0` using `B`
(Section 7, line 209). -/
theorem allSubsets_criticalPairs_of_pairwise {α : Type*} [Preorder α] [WellFoundedLT α]
    (m : MonomialOrder σ) (sys : ReductionSystem R) (ν : R → α)
    (hν : IsValuationCompatible sys ν) (oracle : WeakGroebnerOracle sys)
    (syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R))
    {B : Set (MvPolynomial σ R)} (hG : HasPairGPolyRedStarZero m sys B)
    (hM : ∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) :
    (∀ q : MvPolynomial σ R, IsGPoly m oracle B q → PolyRedStar m sys B q 0) ∧
    (∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :=
  have hweak := pid_weakPolyGroebnerBasis_of_pairwise m sys ν hν hG hM
  ⟨fun _ ⟨_, hFB, _, _, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))),
   fun _ ⟨_, hFB, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2)))⟩

/-- Over a PID `R`, if every G-polynomial of `B` and every genuine **pairwise** M-polynomial of
`B` reduces to `0` using `B`, then `B` is a weak Gröbner basis of `(B)` (Section 7,
lines 207–210). -/
theorem pid_weakPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly
    (m : MonomialOrder σ) (sys : ReductionSystem R)
    {oracle : WeakGroebnerOracle sys} {B : Set (MvPolynomial σ R)}
    (hG : ∀ q : MvPolynomial σ R, IsGPoly m oracle B q → PolyRedStar m sys B q 0)
    (hM_pair : ∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) :
    IsWeakPolyGroebnerBasis m sys B (Ideal.span B) :=
  weakPolyGroebnerBasis_of_criticalPairs m sys (span_pidSyzGen_eq m) hG <| by
    rintro _ ⟨F, hFB, hFnz, b, hb, rfl⟩
    exact mPoly_pairSyzGen_redStar_zero_of_isPairMPoly m sys hM_pair _
      ⟨F, hFB, hFnz, b, pidSyzGen_eq_pairSyzGen m hFnz ▸ hb, rfl⟩

/-- Over a PID `R`, when `oracle` is a `StrongGroebnerOracle`, if every G-polynomial of `B` and
every genuine **pairwise** M-polynomial of `B` reduces to `0` using `B`, then `B` is a strong
Gröbner basis of `(B)` (Section 7, lines 207–210). -/
theorem pid_strongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly
    (m : MonomialOrder σ) (sys : ReductionSystem R)
    {oracle : StrongGroebnerOracle sys} {B : Set (MvPolynomial σ R)}
    (hG : ∀ q : MvPolynomial σ R, IsGPoly m oracle.toWeakGroebnerOracle B q →
      PolyRedStar m sys B q 0)
    (hM_pair : ∀ q : MvPolynomial σ R, IsPairMPoly m B q → PolyRedStar m sys B q 0) :
    IsStrongPolyGroebnerBasis m sys B (Ideal.span B) :=
  strongPolyGroebnerBasis_of_criticalPairs m sys (span_pidSyzGen_eq m) hG <| by
    rintro _ ⟨F, hFB, hFnz, b, hb, rfl⟩
    exact mPoly_pairSyzGen_redStar_zero_of_isPairMPoly m sys hM_pair _
      ⟨F, hFB, hFnz, b, pidSyzGen_eq_pairSyzGen m hFnz ▸ hb, rfl⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- Once `B` is a weak Gröbner basis of `(B)`, every G-polynomial and every M-polynomial of every
finite subset `F ⊆ B` reduces to `0` using `B` (Section 7, line 209). -/
theorem gPoly_and_mPoly_redStar_zero_of_weakPolyGroebnerBasis
    (m : MonomialOrder σ) (sys : ReductionSystem R)
    (oracle : WeakGroebnerOracle sys) {B : Set (MvPolynomial σ R)}
    (hweak : IsWeakPolyGroebnerBasis m sys B (Ideal.span B)) :
    (∀ q : MvPolynomial σ R, IsGPoly m oracle B q → PolyRedStar m sys B q 0) ∧
    (∀ q : MvPolynomial σ R, IsMPoly m (pairSyzGen m) B q → PolyRedStar m sys B q 0) :=
  ⟨fun _ ⟨_, hFB, _, _, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))),
   fun _ ⟨_, hFB, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2)))⟩

end PIDGröbnerInstances

section ConcretePairwiseInstantiations

/-- Over any PID `R` with `divisibilityReductionSystem R`, genuine pairwise G-polynomial and
M-polynomial reduction certifies a weak Gröbner basis of `(B)` (Section 7, lines 206–210). -/
theorem pid_divisibility_weakPolyGroebnerBasis_of_pairwise {σ R : Type*}
    [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [GCDMonoid R]
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ R)}
    (hG : HasPairGPolyRedStarZero m (divisibilityReductionSystem R) B)
    (hM : ∀ q : MvPolynomial σ R, IsPairMPoly m B q →
      PolyRedStar m (divisibilityReductionSystem R) B q 0) :
    IsWeakPolyGroebnerBasis m (divisibilityReductionSystem R) B (Ideal.span B) := by
  let _wfDual : WellFoundedLT (Ideal R)ᵒᵈ := isNoetherian_iff.1 inferInstance
  refine pid_weakPolyGroebnerBasis_of_pairwise m (divisibilityReductionSystem R)
    (fun x : R ↦ OrderDual.toDual (Ideal.span ({x} : Set R))) ⟨?_, ?_⟩ hG hM
  · intro d a _ hd hnd; change Ideal.span ({a} : Set R) < Ideal.span ({d} : Set R)
    exact lt_of_le_of_ne (Ideal.span_singleton_le_span_singleton.2 hd)
      fun heq ↦ hnd (Ideal.span_singleton_le_span_singleton.1 heq.ge)
  · rintro S a c ⟨_, ha0, _, b, hbS, hb_dvd⟩
    exact ⟨b, hbS, fun h ↦ ha0 (by simpa [h] using hb_dvd),
      Ideal.span_singleton_le_span_singleton.2 hb_dvd⟩

/-- Over `ℤ` with `intEuclideanReductionSystem`, genuine pairwise G-polynomial and M-polynomial
reduction certifies a weak Gröbner basis of `(B)` (Section 7, line 210). -/
theorem int_euclidean_weakPolyGroebnerBasis_of_pairwise {σ : Type*}
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ ℤ)}
    (hG : HasPairGPolyRedStarZero m intEuclideanReductionSystem B)
    (hM : ∀ q : MvPolynomial σ ℤ, IsPairMPoly m B q →
      PolyRedStar m intEuclideanReductionSystem B q 0) :
    IsWeakPolyGroebnerBasis m intEuclideanReductionSystem B (Ideal.span B) := by
  refine pid_weakPolyGroebnerBasis_of_pairwise m intEuclideanReductionSystem Int.natAbs ⟨?_,
    fun ⟨_, _, b, hbS, hb0, hle, _⟩ ↦ ⟨b, hbS, hb0, hle⟩⟩ hG hM
  rintro d a ha0 ⟨k, rfl⟩ hnd
  have hd0 : d ≠ 0 := fun h ↦ ha0 (by simp [h])
  have hk2 : 2 ≤ k.natAbs := by
    by_contra hlt; have hk0 : k ≠ 0 := fun h ↦ ha0 (by simp [h])
    rcases Int.natAbs_eq_iff.1 (by have := Int.natAbs_pos.2 hk0; omega : k.natAbs = 1) with
      rfl | rfl <;> [exact hnd (by simp); exact hnd ⟨-1, by ring⟩]
  rw [Int.natAbs_mul]; exact lt_mul_of_one_lt_right (Int.natAbs_pos.2 hd0) hk2

/-- Over `Polynomial k` (for any field `k`) with `polyEuclideanReductionSystem k`, genuine
pairwise G-polynomial and M-polynomial reduction certifies a **strong** Gröbner basis of `(B)`
(Section 7, line 210). -/
theorem poly_euclidean_strongPolyGroebnerBasis_of_pairwise {σ k : Type*}
    [Field k] [GCDMonoid (Polynomial k)] (m : MonomialOrder σ)
    {B : Set (MvPolynomial σ (Polynomial k))}
    (hG : HasPairGPolyRedStarZero m (polyEuclideanReductionSystem k) B)
    (hM : ∀ q : MvPolynomial σ (Polynomial k), IsPairMPoly m B q →
      PolyRedStar m (polyEuclideanReductionSystem k) B q 0) :
    IsStrongPolyGroebnerBasis m (polyEuclideanReductionSystem k) B (Ideal.span B) := by
  have hcompat : IsValuationCompatible (polyEuclideanReductionSystem k) Polynomial.natDegree := by
    refine ⟨fun {d _} ha0 ⟨q, hq⟩ hnd ↦ ?_, fun ⟨_, _, b, hbS, hb0, hle, _⟩ ↦ ⟨b, hbS, hb0, hle⟩⟩
    subst hq
    have hq_pos : 0 < q.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      have hqC := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hqc0 : q.coeff 0 ≠ 0 := fun hq0 ↦ ha0 (by rw [hqC, hq0, map_zero, mul_zero])
      hnd ⟨Polynomial.C (q.coeff 0)⁻¹, by
        nth_rw 1 [hqC]; rw [mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hqc0, map_one, mul_one]⟩
    rw [Polynomial.natDegree_mul (fun h ↦ ha0 (by simp [h])) (fun h ↦ ha0 (by simp [h]))]
    exact Nat.lt_add_of_pos_right hq_pos
  obtain ⟨hGall, hMall⟩ := allSubsets_criticalPairs_of_pairwise m (polyEuclideanReductionSystem k)
    Polynomial.natDegree hcompat (polyStrongGroebnerOracle k).toWeakGroebnerOracle (pidSyzGen m)
    hG hM
  exact strongPolyGroebnerBasis_of_criticalPairs m (polyEuclideanReductionSystem k)
    (span_pidSyzGen_eq m) hGall hMall

/-- Over any field `k` equipped with `fieldReductionSystem k`, genuine pairwise M-polynomial
reduction **alone** (with no G-polynomial hypothesis) certifies a **strong** Gröbner basis of
`(B)` (Section 7, line 210). -/
theorem field_strongPolyGroebnerBasis_of_pairwise_mPoly {σ k : Type*} [Field k] [GCDMonoid k]
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ k)}
    (hM : ∀ q : MvPolynomial σ k, IsPairMPoly m B q →
      PolyRedStar m (fieldReductionSystem k) B q 0) :
    IsStrongPolyGroebnerBasis m (fieldReductionSystem k) B (Ideal.span B) := by
  classical
  have hweak : IsWeakPolyGroebnerBasis m (fieldReductionSystem k) B (Ideal.span B) :=
    weakPolyGroebnerBasis_of_headCoeffRed m (fieldReductionSystem k) (span_pidSyzGen_eq m)
      (fun F hFB hFnz c hc_span hc0 ↦ by
        obtain ⟨p₀, hp₀F⟩ : F.Nonempty := by
          by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he, hc0] at hc_span
        exact ⟨{p₀}, by simpa using hFB hp₀F, by simp [hFnz p₀ hp₀F],
          by simp [ht_le_lcmTerm m hp₀F], 0, (fieldReductionSystem k).redFinset_zero_of_dvd hc0
            (Finset.mem_image_of_mem _ (Finset.mem_singleton_self _))
            ((hc_ne_zero_iff m).2 (hFnz p₀ hp₀F)).isUnit.dvd⟩)
      fun _ ⟨F, hFB, hFnz, b, hb, hq⟩ ↦ hq ▸ mPoly_pairSyzGen_redStar_zero_of_isPairMPoly m
        (fieldReductionSystem k) hM _ ⟨F, hFB, hFnz, b, pidSyzGen_eq_pairSyzGen m hFnz ▸ hb, rfl⟩
  refine strongPolyGroebnerBasis_of_criticalPairs m (fieldReductionSystem k) (span_pidSyzGen_eq m)
    (oracle := fieldStrongGroebnerOracle k)
    (fun _ ⟨_, hFB, _, _, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))))
    (fun _ ⟨_, hFB, _, _, _, hq⟩ ↦ hq ▸ hweak.2.2 _
      (Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB p.2))))

/-- Specialization of `pid_strongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly` to any field `k`
equipped with `fieldReductionSystem k` and `fieldStrongGroebnerOracle k` (Section 7, line 210). -/
theorem fieldStrongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly
    {σ k : Type*} [Field k] [GCDMonoid k] (m : MonomialOrder σ) {B : Set (MvPolynomial σ k)}
    (hG : ∀ q : MvPolynomial σ k, IsGPoly m (fieldStrongGroebnerOracle k).toWeakGroebnerOracle B q →
      PolyRedStar m (fieldReductionSystem k) B q 0)
    (hM_pair : ∀ q : MvPolynomial σ k, IsPairMPoly m B q →
      PolyRedStar m (fieldReductionSystem k) B q 0) :
    IsStrongPolyGroebnerBasis m (fieldReductionSystem k) B (Ideal.span B) :=
  pid_strongPolyGroebnerBasis_of_gPoly_and_pairwise_mPoly m (fieldReductionSystem k)
    (oracle := fieldStrongGroebnerOracle k) hG hM_pair

private lemma polyRedSet_C_mul_field {σ k : Type*} [Field k] (m : MonomialOrder σ)
    {B : Set (MvPolynomial σ k)} {a : k} (ha0 : a ≠ 0) {p q : MvPolynomial σ k}
    (h : polyRedSet m (fieldReductionSystem k) B p q) :
    polyRedSet m (fieldReductionSystem k) B (MvPolynomial.C a * p) (MvPolynomial.C a * q) := by
  classical
  obtain ⟨F, hFB, hFne, hFnz, t, _, hle, d, g, ⟨hSne, hpt0, rfl, hbS⟩, hc_eq, hq⟩ := h
  have hcoeff : (MvPolynomial.C a * p).coeff t = a * p.coeff t := MvPolynomial.coeff_C_mul t a p
  refine ⟨F, hFB, hFne, hFnz, t, MvPolynomial.mem_support_iff.2 (hcoeff ▸ mul_ne_zero ha0 hpt0),
    hle, 0, fun f ↦ a * g f, ⟨hSne, hcoeff.symm ▸ mul_ne_zero ha0 hpt0, rfl, hbS⟩, ?_, ?_⟩
  · rw [add_zero] at hc_eq
    rw [hcoeff, hc_eq, Finset.mul_sum, add_zero]
    exact Finset.sum_congr rfl fun f _ ↦ (mul_assoc a (g f) _).symm
  · rw [hq, mul_sub, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun f _ ↦ by rw [← mul_assoc, MvPolynomial.C_mul_monomial]

private lemma polyRedStar_C_mul_field {σ k : Type*} [Field k] (m : MonomialOrder σ)
    {B : Set (MvPolynomial σ k)} (a : k) {p q : MvPolynomial σ k}
    (h : PolyRedStar m (fieldReductionSystem k) B p q) :
    PolyRedStar m (fieldReductionSystem k) B (MvPolynomial.C a * p) (MvPolynomial.C a * q) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp only [map_zero, zero_mul]; exact .refl
  · induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact ih.tail (polyRedSet_C_mul_field m ha0 hstep)

private lemma pairMPoly_eq_C_mul_sPolynomial {σ k : Type*} [Field k] [GCDMonoid k]
    (m : MonomialOrder σ) {p₁ p₂ : MvPolynomial σ k} (hp₂ : p₂ ≠ 0) :
    pairMPoly m p₁ p₂ =
      MvPolynomial.C (Classical.choose (dvd_lcm_left (hc m p₁) (hc m p₂)) * (hc m p₂)⁻¹) *
        m.sPolynomial p₁ p₂ := by
  have hc₂0 : hc m p₂ ≠ 0 := (hc_ne_zero_iff m).2 hp₂
  set k₁ : k := Classical.choose (dvd_lcm_left (hc m p₁) (hc m p₂))
  set k₂ : k := Classical.choose (dvd_lcm_right (hc m p₁) (hc m p₂))
  have hk_eq : hc m p₁ * k₁ = hc m p₂ * k₂ :=
    (Classical.choose_spec (dvd_lcm_left (hc m p₁) (hc m p₂))).symm.trans
      (Classical.choose_spec (dvd_lcm_right (hc m p₁) (hc m p₂)))
  have hr₂ : (k₁ * (hc m p₂)⁻¹) * hc m p₂ = k₁ := by
    rw [mul_assoc, inv_mul_cancel₀ hc₂0, mul_one]
  have hr₁ : (k₁ * (hc m p₂)⁻¹) * hc m p₁ = k₂ := by
    calc (k₁ * (hc m p₂)⁻¹) * hc m p₁ = (hc m p₁ * k₁) * (hc m p₂)⁻¹ := by ring
      _ = k₂ * (hc m p₂ * (hc m p₂)⁻¹) := by rw [hk_eq]; ring
      _ = k₂ := by rw [mul_inv_cancel₀ hc₂0, mul_one]
  rw [MonomialOrder.sPolynomial_def, mul_sub, ← mul_assoc, ← mul_assoc,
    MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial]
  change _ = monomial (ht m p₁ ⊔ ht m p₂ - ht m p₁) ((k₁ * (hc m p₂)⁻¹) * hc m p₂) * p₁ -
    monomial (ht m p₁ ⊔ ht m p₂ - ht m p₂) ((k₁ * (hc m p₂)⁻¹) * hc m p₁) * p₂
  rw [hr₂, hr₁]; rfl

/-- Over any field `k` equipped with `fieldReductionSystem k`, reduction of all pairwise canonical
S-polynomials `m.sPolynomial p₁ p₂` of nonzero elements `p₁, p₂ ∈ B` certifies a **strong**
Gröbner basis of `(B)` (Section 7, line 210). -/
theorem field_strongPolyGroebnerBasis_of_pairwise_sPoly {σ k : Type*} [Field k]
    (m : MonomialOrder σ) {B : Set (MvPolynomial σ k)}
    (hS : ∀ p₁ ∈ B, ∀ p₂ ∈ B, p₁ ≠ 0 → p₂ ≠ 0 →
      PolyRedStar m (fieldReductionSystem k) B (m.sPolynomial p₁ p₂) 0) :
    IsStrongPolyGroebnerBasis m (fieldReductionSystem k) B (Ideal.span B) := by
  classical
  let _gcd : GCDMonoid k := EuclideanDomain.gcdMonoid k
  refine field_strongPolyGroebnerBasis_of_pairwise_mPoly m ?_
  rintro q ⟨p₁, hp₁B, p₂, hp₂B, hp₁0, hp₂0, rfl⟩
  rw [pairMPoly_eq_C_mul_sPolynomial m hp₂0]
  simpa using polyRedStar_C_mul_field m
    (Classical.choose (dvd_lcm_left (hc m p₁) (hc m p₂)) * (hc m p₂)⁻¹)
    (hS p₁ hp₁B p₂ hp₂B hp₁0 hp₂0)

end ConcretePairwiseInstantiations

end Papers.arxiv_2306_09602
