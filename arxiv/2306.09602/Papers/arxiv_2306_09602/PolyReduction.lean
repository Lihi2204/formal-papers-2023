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

public import Mathlib.Data.Multiset.DershowitzManna
public import Mathlib.RingTheory.MvPolynomial.Groebner
public import Papers.arxiv_2306_09602.ReductionRing
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Preliminaries: Head Monomials, Polynomial Reduction, and Minimal Monomials

Formalizes Section 3 ("Preliminaries") of Kapur and Narendran (`arXiv:2306.09602`):

- `ht`, `hc`, `hd`, `rest`: head-term $HT(p)$, head-coefficient $HC(p)$, head-monomial $HD(p)$,
  and tail $Rest(p) = p - HD(p)$ of a multivariate polynomial $p \in R[x_1, \dots, x_n]$ with
  respect to a monomial order `m : MonomialOrder σ`.
- `polyRedOne`, `polyRedFinset`, `polyRedSet`, `PolyRedStar`, `IsPolyNormalForm`: single- and
  multi-polynomial reduction relations induced by a reduction system on $R$ (Section 3,
  conditions (i)–(ii) and multi-polynomial extension), together with monomial shift invariance.
- `wellFounded_polyRed` and `exists_polyRedStar_isPolyNormalForm`: well-foundedness of polynomial
  reduction via the Dershowitz–Manna multiset ordering (`Multiset.wellFounded_isDershowitzMannaLT`)
  and existence of polynomial normal forms.
- `IsWeakPolyGroebnerBasis` and `IsStrongPolyGroebnerBasis`: weak and strong Gröbner bases for
  ideals of $R[x_1, \dots, x_n]$.
- `MonomialDivides`, `minMon`, `minTerm`, and `finite_minTerm`: divisibility-minimal monomials
  $MinMon(M)$, minimal terms $MinTerm(T)$, and finiteness of $MinTerm(T)$.

## Main declarations

- `Papers.arxiv_2306_09602.ht`, `Papers.arxiv_2306_09602.hc`,
  `Papers.arxiv_2306_09602.hd`, `Papers.arxiv_2306_09602.rest`: leading-term operators.
- `Papers.arxiv_2306_09602.polyRedFinset`, `Papers.arxiv_2306_09602.polyRedSet`,
  `Papers.arxiv_2306_09602.PolyRedStar`, `Papers.arxiv_2306_09602.IsPolyNormalForm`:
  polynomial reduction and normal forms.
- `Papers.arxiv_2306_09602.polyRedFinset_mul_monomial`,
  `Papers.arxiv_2306_09602.polyRedSet_mul_monomial`,
  `Papers.arxiv_2306_09602.polyRedStar_mul_monomial`: monomial shift invariance of reduction.
- `Papers.arxiv_2306_09602.wellFounded_polyRed`: well-foundedness of polynomial reduction.
- `Papers.arxiv_2306_09602.IsWeakPolyGroebnerBasis`,
  `Papers.arxiv_2306_09602.IsStrongPolyGroebnerBasis`: polynomial Gröbner basis predicates.
- `Papers.arxiv_2306_09602.minMon`, `Papers.arxiv_2306_09602.minTerm`,
  `Papers.arxiv_2306_09602.finite_minTerm`: minimal monomials, terms, and finiteness.

## Source correspondence

Corresponds to Section 3 of `main.tex` (lines 106–127).
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section LeadingTerms

variable {σ R : Type*} [CommRing R] (m : MonomialOrder σ)

/-- Head-term $HT(p)$ of a polynomial `p` with respect to `m`. -/
noncomputable def ht (p : MvPolynomial σ R) : σ →₀ ℕ :=
  m.degree p

/-- Head-coefficient $HC(p)$ of a polynomial `p` with respect to `m`. -/
noncomputable def hc (p : MvPolynomial σ R) : R :=
  m.leadingCoeff p

/-- Head-monomial $HD(p) = HC(p) \cdot HT(p)$ of a polynomial `p` with respect to `m`. -/
noncomputable def hd (p : MvPolynomial σ R) : MvPolynomial σ R :=
  m.leadingTerm p

/-- Tail $Rest(p) = p - HD(p)$ of a polynomial `p` with respect to `m`. -/
noncomputable def rest (p : MvPolynomial σ R) : MvPolynomial σ R :=
  p - m.leadingTerm p

/-- Unfolding lemma for `ht`. -/
lemma ht_def (p : MvPolynomial σ R) : ht m p = m.degree p := rfl

/-- Unfolding lemma for `hc`. -/
lemma hc_def (p : MvPolynomial σ R) : hc m p = m.leadingCoeff p := rfl

/-- Unfolding lemma for `hd`. -/
lemma hd_def (p : MvPolynomial σ R) : hd m p = m.leadingTerm p := rfl

/-- Unfolding lemma for `rest`. -/
lemma rest_def (p : MvPolynomial σ R) : rest m p = p - m.leadingTerm p := rfl

@[simp]
lemma ht_zero : ht m (0 : MvPolynomial σ R) = 0 := m.degree_zero

@[simp]
lemma hc_zero : hc m (0 : MvPolynomial σ R) = 0 := m.leadingCoeff_zero

@[simp]
lemma hd_zero : hd m (0 : MvPolynomial σ R) = 0 := m.leadingTerm_zero

@[simp]
lemma rest_zero : rest m (0 : MvPolynomial σ R) = 0 := by simp [rest]

@[simp]
lemma hd_add_rest (p : MvPolynomial σ R) : hd m p + rest m p = p :=
  add_sub_cancel (m.leadingTerm p) p

@[simp]
lemma coeff_ht (p : MvPolynomial σ R) : p.coeff (ht m p) = hc m p := rfl

lemma hc_ne_zero_iff {p : MvPolynomial σ R} : hc m p ≠ 0 ↔ p ≠ 0 :=
  m.leadingCoeff_ne_zero_iff

lemma hc_eq_zero_iff {p : MvPolynomial σ R} : hc m p = 0 ↔ p = 0 :=
  m.leadingCoeff_eq_zero_iff

lemma ht_mem_support {p : MvPolynomial σ R} (hp : p ≠ 0) : ht m p ∈ p.support :=
  m.degree_mem_support hp

lemma le_ht {p : MvPolynomial σ R} {t : σ →₀ ℕ} (ht' : t ∈ p.support) : t ≼[m] ht m p :=
  m.le_degree ht'

lemma coeff_eq_zero_of_gt_ht {p : MvPolynomial σ R} {t : σ →₀ ℕ} (h : ht m p ≺[m] t) :
    p.coeff t = 0 :=
  m.coeff_eq_zero_of_lt h

lemma rest_support_lt {p : MvPolynomial σ R} {t : σ →₀ ℕ}
    (ht' : t ∈ (rest m p).support) : t ≺[m] ht m p := by
  classical
  have hle : t ≼[m] ht m p := by
    have hsub := Finset.mem_union.1 (Finsupp.support_sub ht')
    rcases hsub with hp' | hlt'
    · exact m.le_degree hp'
    · exact le_trans (m.le_degree hlt') (m.degree_monomial_le _)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have htinj : t = ht m p := m.toSyn.injective heq
  subst htinj
  rw [MvPolynomial.mem_support_iff, rest, MvPolynomial.coeff_sub,
    MonomialOrder.leadingTerm, ht, MvPolynomial.coeff_monomial, ite_eq_left rfl,
    MonomialOrder.leadingCoeff, sub_self] at ht'
  exact ht' rfl

end LeadingTerms

section PolyReduction

variable {σ R : Type*} [CommRing R] (m : MonomialOrder σ) (sys : ReductionSystem R)

/-- Single-polynomial reduction `p → q` using `p₁` (Section 3, conditions (i)–(ii)):
`p` contains a monomial `c t` with `HT(p₁) ≤ t`, `c → d` using `HC(p₁)` where `c = k * HC(p₁) + d`,
and `q = p - k * (t - HT(p₁)) * p₁`. -/
def polyRedOne (p₁ p q : MvPolynomial σ R) : Prop :=
  p₁ ≠ 0 ∧ ∃ (t : σ →₀ ℕ), t ∈ p.support ∧ ht m p₁ ≤ t ∧
    ∃ (d k : R), sys.redOne (hc m p₁) (p.coeff t) d ∧
      p.coeff t = k * hc m p₁ + d ∧
      q = p - monomial (t - ht m p₁) k * p₁

/-- Multi-polynomial one-step reduction `p → q` using a finite set `F` of nonzero polynomials
(Section 3, line 121): `p` has a monomial `c t` divisible by `HT(f)` for every `f ∈ F`,
`c → d` in `R` using `{HC(f) | f ∈ F}` with `c = ∑ f : F, k f * HC(f) + d`, and
`q = p - ∑ f : F, k f * (t - HT(f)) * f`. -/
def polyRedFinset (F : Finset (MvPolynomial σ R)) (p q : MvPolynomial σ R) : Prop :=
  F.Nonempty ∧ (∀ f ∈ F, f ≠ 0) ∧ ∃ (t : σ →₀ ℕ), t ∈ p.support ∧
    (∀ f ∈ F, ht m f ≤ t) ∧
    ∃ (d : R) (k : F → R),
      (by classical exact sys.redFinset (F.image (hc m)) (p.coeff t) d) ∧
      p.coeff t = (∑ f : F, k f * hc m f.1) + d ∧
      q = p - ∑ f : F, monomial (t - ht m f.1) (k f) * f.1

/-- One-step polynomial reduction `p → q` using a subset `B : Set (MvPolynomial σ R)`. -/
def polyRedSet (B : Set (MvPolynomial σ R)) (p q : MvPolynomial σ R) : Prop :=
  ∃ F : Finset (MvPolynomial σ R), (F : Set (MvPolynomial σ R)) ⊆ B ∧ polyRedFinset m sys F p q

/-- Unfolding lemma for `polyRedSet`. -/
lemma polyRedSet_def (B : Set (MvPolynomial σ R)) (p q : MvPolynomial σ R) :
    polyRedSet m sys B p q =
      ∃ F : Finset (MvPolynomial σ R), (F : Set (MvPolynomial σ R)) ⊆ B ∧
        polyRedFinset m sys F p q := rfl

/-- Characterization of `polyRedSet`. -/
@[simp, grind =]
lemma polyRedSet_iff {B : Set (MvPolynomial σ R)} {p q : MvPolynomial σ R} :
    polyRedSet m sys B p q ↔
      ∃ F : Finset (MvPolynomial σ R), (F : Set (MvPolynomial σ R)) ⊆ B ∧
        polyRedFinset m sys F p q := Iff.rfl

/-- Reflexive-transitive closure `p →* q` of polynomial reduction using `B`. -/
abbrev PolyRedStar (B : Set (MvPolynomial σ R)) :
    MvPolynomial σ R → MvPolynomial σ R → Prop :=
  Relation.ReflTransGen (polyRedSet m sys B)

/-- A polynomial `p` is in normal form with respect to `B` iff no reduction step applies to `p`. -/
def IsPolyNormalForm (B : Set (MvPolynomial σ R)) (p : MvPolynomial σ R) : Prop :=
  ∀ q : MvPolynomial σ R, ¬ polyRedSet m sys B p q

/-- Unfolding lemma for `IsPolyNormalForm`. -/
lemma isPolyNormalForm_def (B : Set (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    IsPolyNormalForm m sys B p = ∀ q : MvPolynomial σ R, ¬ polyRedSet m sys B p q := rfl

/-- Characterization of `IsPolyNormalForm`. -/
@[simp, grind =]
lemma isPolyNormalForm_iff {B : Set (MvPolynomial σ R)} {p : MvPolynomial σ R} :
    IsPolyNormalForm m sys B p ↔ ∀ q : MvPolynomial σ R, ¬ polyRedSet m sys B p q := Iff.rfl

/-- `0` is always in normal form with respect to any set `B`. -/
theorem isPolyNormalForm_zero (B : Set (MvPolynomial σ R)) : IsPolyNormalForm m sys B 0 := by
  rintro q ⟨F, _, _, _, t, ht0, _⟩
  simp at ht0

/-- Single-polynomial reduction is equivalent to finite-set reduction on `{p₁}`. -/
theorem polyRedOne_iff_polyRedFinset_singleton {p₁ p q : MvPolynomial σ R} :
    polyRedOne m sys p₁ p q ↔ polyRedFinset m sys {p₁} p q := by
  classical
  constructor
  · rintro ⟨hp₁, t, htp, hle, d, k, hred, hc_eq, hq⟩
    refine ⟨⟨p₁, Finset.mem_singleton_self p₁⟩, by simp [hp₁], t, htp, by simp [hle],
      d, fun _ ↦ k, ?_, ?_, ?_⟩
    · rw [Finset.image_singleton]
      exact hred
    · simpa using hc_eq
    · simpa using hq
  · rintro ⟨_, hne, t, htp, hle, d, k, hred, hc_eq, hq⟩
    have hp₁ : p₁ ≠ 0 := hne p₁ (Finset.mem_singleton_self p₁)
    have hle' : ht m p₁ ≤ t := hle p₁ (Finset.mem_singleton_self p₁)
    refine ⟨hp₁, t, htp, hle', d, k ⟨p₁, Finset.mem_singleton_self p₁⟩, ?_, ?_, ?_⟩
    · rw [Finset.image_singleton] at hred
      exact hred
    · simp only [Finset.univ_unique, Finset.default_singleton, Finset.sum_singleton] at hc_eq
      exact hc_eq
    · simp only [Finset.univ_unique, Finset.default_singleton, Finset.sum_singleton] at hq
      exact hq

/-- Enlarging the reducer set preserves one-step polynomial reduction. -/
theorem polyRedSet_mono {B₁ B₂ : Set (MvPolynomial σ R)} (hBB : B₁ ⊆ B₂)
    {p q : MvPolynomial σ R} (h : polyRedSet m sys B₁ p q) : polyRedSet m sys B₂ p q := by
  obtain ⟨F, hFB, hred⟩ := h
  exact ⟨F, hFB.trans hBB, hred⟩

/-- Enlarging the reducer set preserves multi-step polynomial reduction. -/
theorem polyRedStar_mono {B₁ B₂ : Set (MvPolynomial σ R)} (hBB : B₁ ⊆ B₂)
    {p q : MvPolynomial σ R} (h : PolyRedStar m sys B₁ p q) : PolyRedStar m sys B₂ p q := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (polyRedSet_mono m sys hBB hstep)

/-- One-step finite-set polynomial reduction is invariant under left multiplication by a
monic monomial `monomial w 1`. -/
theorem polyRedFinset_mul_monomial {F : Finset (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    (h : polyRedFinset m sys F p q) (w : σ →₀ ℕ) :
    polyRedFinset m sys F (monomial w 1 * p) (monomial w 1 * q) := by
  classical
  obtain ⟨hFne, hFnz, t, htp, hle, d, k, hredR, hc_eq, hq⟩ := h
  have hcoeff : (monomial w 1 * p).coeff (w + t) = p.coeff t := by
    rw [MvPolynomial.coeff_monomial_mul, one_mul]
  have hwt_supp : w + t ∈ (monomial w 1 * p).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff]
    exact MvPolynomial.mem_support_iff.1 htp
  refine ⟨hFne, hFnz, w + t, hwt_supp, fun f hf ↦ (hle f hf).trans le_add_self, d, k,
    hcoeff.symm ▸ hredR, hcoeff.symm ▸ hc_eq, ?_⟩
  rw [hq, mul_sub, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
  have hexp : w + (t - ht m f.1) = w + t - ht m f.1 := by
    ext i
    exact (Nat.add_sub_assoc (hle f.1 f.2 i) (w i)).symm
  rw [hexp]

/-- One-step set polynomial reduction is invariant under left multiplication by `monomial w 1`. -/
theorem polyRedSet_mul_monomial {B : Set (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    (h : polyRedSet m sys B p q) (w : σ →₀ ℕ) :
    polyRedSet m sys B (monomial w 1 * p) (monomial w 1 * q) := by
  obtain ⟨F, hFB, hred⟩ := h
  exact ⟨F, hFB, polyRedFinset_mul_monomial m sys hred w⟩

/-- Multi-step polynomial reduction is invariant under left multiplication by `monomial w 1`. -/
theorem polyRedStar_mul_monomial {B : Set (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    (h : PolyRedStar m sys B p q) (w : σ →₀ ℕ) :
    PolyRedStar m sys B (monomial w 1 * p) (monomial w 1 * q) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (polyRedSet_mul_monomial m sys hstep w)

/-- One-step polynomial reduction preserves the coset modulo `Ideal.span B`. -/
theorem sub_mem_span_of_polyRedSet {B : Set (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    (h : polyRedSet m sys B p q) : p - q ∈ Ideal.span B := by
  obtain ⟨F, hFB, _, _, t, _, _, d, k, _, _, hq⟩ := h
  have hsub : p - q = ∑ f : F, monomial (t - ht m f.1) (k f) * f.1 := by
    rw [hq]; ring
  rw [hsub]
  refine Ideal.sum_mem _ fun f _ ↦ ?_
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (hFB f.2))

/-- Multi-step polynomial reduction preserves the coset modulo `Ideal.span B`. -/
theorem sub_mem_span_of_polyRedStar {B : Set (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    (h : PolyRedStar m sys B p q) : p - q ∈ Ideal.span B := by
  induction h with
  | refl => simp
  | @tail y z _ hstep ih =>
    have h1 := sub_mem_span_of_polyRedSet m sys hstep
    have h2 : p - z = (p - y) + (y - z) := by ring
    rw [h2]
    exact Ideal.add_mem _ ih h1

lemma coeff_eq_of_polyRedFinset_of_gt {F : Finset (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    {t u : σ →₀ ℕ} (ht_gt : t ≺[m] u)
    (h : ∃ k : F → R, (∀ f ∈ F, ht m f ≤ t) ∧
      q = p - ∑ f : F, monomial (t - ht m f.1) (k f) * f.1) :
    q.coeff u = p.coeff u := by
  obtain ⟨k, hle, hq⟩ := h
  rw [hq, MvPolynomial.coeff_sub, sub_eq_self, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun f _ ↦ ?_
  apply m.coeff_eq_zero_of_lt
  have hdeg_le : m.degree (monomial (t - ht m f.1) (k f) * f.1) ≼[m] t := by
    classical
    have hmon : m.degree (monomial (t - ht m f.1) (k f)) ≤ t - ht m f.1 := by
      rw [m.degree_monomial]
      split_ifs
      · exact zero_le
      · exact le_rfl
    have hle' : m.degree (monomial (t - ht m f.1) (k f)) + m.degree f.1 ≤ t :=
      (add_le_add_left hmon _).trans_eq (tsub_add_cancel_of_le (hle f.1 f.2))
    exact le_trans m.degree_mul_le (m.toSyn_monotone hle')
  exact lt_of_le_of_lt hdeg_le ht_gt

lemma coeff_eq_of_polyRedFinset_at {F : Finset (MvPolynomial σ R)} {p q : MvPolynomial σ R}
    {t : σ →₀ ℕ} {d : R} {k : F → R} (hle : ∀ f ∈ F, ht m f ≤ t)
    (hc_eq : p.coeff t = (∑ f : F, k f * hc m f.1) + d)
    (hq : q = p - ∑ f : F, monomial (t - ht m f.1) (k f) * f.1) :
    q.coeff t = d := by
  rw [hq, MvPolynomial.coeff_sub, MvPolynomial.coeff_sum]
  have hsum : (∑ f : F, (monomial (t - ht m f.1) (k f) * f.1).coeff t) =
      ∑ f : F, k f * hc m f.1 := by
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    have ht_eq : t = (t - ht m f.1) + ht m f.1 := (tsub_add_cancel_of_le (hle f.1 f.2)).symm
    conv_lhs => arg 2; rw [ht_eq]
    rw [MvPolynomial.coeff_monomial_mul]
    rfl
  rw [hsum, hc_eq]
  ring

/-! ### Well-foundedness of polynomial reduction via Dershowitz–Manna multiset order -/

private structure CoeffNode (m : MonomialOrder σ) (sys : ReductionSystem R) where
  val : m.syn × R

private def coeffNodeLt {m : MonomialOrder σ} {sys : ReductionSystem R}
    (x y : CoeffNode m sys) : Prop :=
  x.val.1 < y.val.1 ∨
    (x.val.1 = y.val.1 ∧
      Relation.TransGen (fun c a ↦ ∃ S : Finset R, sys.redFinset S a c) x.val.2 y.val.2)

private lemma coeffNodeLt_irrefl {m : MonomialOrder σ} {sys : ReductionSystem R}
    (x : CoeffNode m sys) : ¬ coeffNodeLt x x := by
  rintro (h1 | ⟨_, h2⟩)
  · exact lt_irrefl _ h1
  · have := sys.wf_red.transGen
    exact irrefl _ h2

private lemma coeffNodeLt_trans {m : MonomialOrder σ} {sys : ReductionSystem R}
    {x y z : CoeffNode m sys} (hxy : coeffNodeLt x y) (hyz : coeffNodeLt y z) :
    coeffNodeLt x z := by
  rcases hxy with h1 | ⟨heq1, htr1⟩
  · rcases hyz with h2 | ⟨heq2, _⟩
    · exact .inl (h1.trans h2)
    · exact .inl (heq2 ▸ h1)
  · rcases hyz with h2 | ⟨heq2, htr2⟩
    · exact .inl (heq1 ▸ h2)
    · exact .inr ⟨heq1.trans heq2, htr1.trans htr2⟩

private instance instPreorderCoeffNode (m : MonomialOrder σ) (sys : ReductionSystem R) :
    Preorder (CoeffNode m sys) :=
  { le := fun x y ↦ x = y ∨ coeffNodeLt x y
    lt := fun x y ↦ coeffNodeLt x y
    le_refl := fun _ ↦ .inl rfl
    le_trans := fun {_ _ _} hab hbc ↦ by
      rcases hab with rfl | hab
      · exact hbc
      · rcases hbc with rfl | hbc
        · exact .inr hab
        · exact .inr (coeffNodeLt_trans hab hbc)
    lt_iff_le_not_ge := by
      intros
      refine ⟨fun h ↦ ⟨.inr h, ?_⟩, fun ⟨hle, hnot⟩ ↦ ?_⟩
      · rintro (rfl | hba)
        · exact coeffNodeLt_irrefl _ h
        · exact coeffNodeLt_irrefl _ (coeffNodeLt_trans h hba)
      · rcases hle with rfl | hab
        · exact False.elim (hnot (.inl rfl))
        · exact hab }

private instance instWellFoundedLTCoeffNode (m : MonomialOrder σ) (sys : ReductionSystem R) :
    WellFoundedLT (CoeffNode m sys) :=
  ⟨by
    rintro ⟨⟨s, r⟩⟩
    induction s using m.wellFoundedLT_syn.induction generalizing r with
    | ind s ihs =>
      induction r using sys.wf_red.transGen.induction with
      | h r ihr =>
        refine Acc.intro (⟨(s, r)⟩ : CoeffNode m sys) fun x hlt ↦ ?_
        rcases x with ⟨⟨s', r'⟩⟩
        rcases hlt with h1 | ⟨heq, h2⟩
        · exact ihs s' h1 r'
        · dsimp only at heq
          subst heq
          exact ihr r' h2⟩

private noncomputable def polyMultiset (p : MvPolynomial σ R) : Multiset (CoeffNode m sys) :=
  p.support.val.map fun t ↦ ⟨(m.toSyn t, p.coeff t)⟩

private lemma polyMultiset_dm_lt_of_polyRedFinset {F : Finset (MvPolynomial σ R)}
    {p q : MvPolynomial σ R} (h : polyRedFinset m sys F p q) :
    Multiset.IsDershowitzMannaLT (polyMultiset m sys q) (polyMultiset m sys p) := by
  classical
  obtain ⟨_, _, t, htp, hle, d, k, hredR, hc_eq, hq⟩ := h
  have hgt_coeff : ∀ u : σ →₀ ℕ, t ≺[m] u → q.coeff u = p.coeff u := fun u hu ↦
    coeff_eq_of_polyRedFinset_of_gt m hu ⟨k, hle, hq⟩
  have hat_coeff : q.coeff t = d :=
    coeff_eq_of_polyRedFinset_at m hle hc_eq hq
  let A_p := p.support.filter (fun u ↦ t ≺[m] u)
  let B_p := p.support.filter (fun u ↦ ¬ t ≺[m] u)
  let A_q := q.support.filter (fun u ↦ t ≺[m] u)
  let B_q := q.support.filter (fun u ↦ ¬ t ≺[m] u)
  have hA_eq : A_q = A_p := by
    ext u
    simp only [A_q, A_p, Finset.mem_filter, MvPolynomial.mem_support_iff]
    constructor
    · rintro ⟨hqu, htu⟩
      rw [hgt_coeff u htu] at hqu
      exact ⟨hqu, htu⟩
    · rintro ⟨hpu, htu⟩
      rw [← hgt_coeff u htu] at hpu
      exact ⟨hpu, htu⟩
  have hX_eq : (A_q.val.map fun u ↦ (⟨(m.toSyn u, q.coeff u)⟩ : CoeffNode m sys)) =
      (A_p.val.map fun u ↦ (⟨(m.toSyn u, p.coeff u)⟩ : CoeffNode m sys)) := by
    rw [hA_eq]
    refine Multiset.map_congr rfl fun u hu ↦ ?_
    have htu : t ≺[m] u := (Finset.mem_filter.1 hu).2
    rw [hgt_coeff u htu]
  let X := A_p.val.map fun u ↦ (⟨(m.toSyn u, p.coeff u)⟩ : CoeffNode m sys)
  let Y := B_q.val.map fun u ↦ (⟨(m.toSyn u, q.coeff u)⟩ : CoeffNode m sys)
  let Z := B_p.val.map fun u ↦ (⟨(m.toSyn u, p.coeff u)⟩ : CoeffNode m sys)
  have htp_B : t ∈ B_p := Finset.mem_filter.2 ⟨htp, lt_irrefl _⟩
  have hz_mem : (⟨(m.toSyn t, p.coeff t)⟩ : CoeffNode m sys) ∈ Z :=
    Multiset.mem_map.2 ⟨t, htp_B, rfl⟩
  refine ⟨X, Y, Z, ?_, ?_, ?_, ?_⟩
  · intro hZ0
    rw [hZ0] at hz_mem
    exact Multiset.notMem_zero _ hz_mem
  · have hpart_q : q.support.val = A_q.val + B_q.val := by
      simp only [A_q, B_q, Finset.filter_val]
      exact (Multiset.filter_add_not (fun u ↦ t ≺[m] u) q.support.val).symm
    rw [polyMultiset, hpart_q, Multiset.map_add, hX_eq]
  · have hpart_p : p.support.val = A_p.val + B_p.val := by
      simp only [A_p, B_p, Finset.filter_val]
      exact (Multiset.filter_add_not (fun u ↦ t ≺[m] u) p.support.val).symm
    rw [polyMultiset, hpart_p, Multiset.map_add]
  · intro y hy
    obtain ⟨u, huB, rfl⟩ := Multiset.mem_map.1 hy
    have hnot_gt : ¬ t ≺[m] u := (Finset.mem_filter.1 huB).2
    have hle_t : u ≼[m] t := not_lt.1 hnot_gt
    refine ⟨⟨(m.toSyn t, p.coeff t)⟩, hz_mem, ?_⟩
    rcases lt_or_eq_of_le hle_t with hlt | heq
    · exact .inl hlt
    · have hut : u = t := m.toSyn.injective heq
      subst hut
      refine .inr ⟨rfl, Relation.TransGen.single ?_⟩
      rw [hat_coeff]
      exact ⟨_, hredR⟩

/-- **Well-foundedness of polynomial reduction** (Section 3, line 115). -/
theorem wellFounded_polyRed :
    WellFounded
      (fun q p : MvPolynomial σ R ↦ ∃ B : Set (MvPolynomial σ R), polyRedSet m sys B p q) := by
  refine Subrelation.wf (r := InvImage Multiset.IsDershowitzMannaLT (polyMultiset m sys)) ?_
    (InvImage.wf (polyMultiset m sys) Multiset.wellFounded_isDershowitzMannaLT)
  rintro q p ⟨B, F, _, hred⟩
  exact polyMultiset_dm_lt_of_polyRedFinset m sys hred

/-- Every polynomial `p : MvPolynomial σ R` reduces to at least one normal form with respect to
any set `B`. -/
theorem exists_polyRedStar_isPolyNormalForm (B : Set (MvPolynomial σ R)) (p : MvPolynomial σ R) :
    ∃ q : MvPolynomial σ R, PolyRedStar m sys B p q ∧ IsPolyNormalForm m sys B q := by
  induction p using (wellFounded_polyRed m sys).induction with
  | h p ih =>
    by_cases hnf : IsPolyNormalForm m sys B p
    · exact ⟨p, .refl, hnf⟩
    · simp only [isPolyNormalForm_iff, not_forall, not_not] at hnf
      obtain ⟨q, hstep⟩ := hnf
      obtain ⟨r, hqr, hrnf⟩ := ih q ⟨B, hstep⟩
      exact ⟨r, .head hstep hqr, hrnf⟩

end PolyReduction

section PolyGroebnerDefs

variable {σ R : Type*} [CommRing R] (m : MonomialOrder σ) (sys : ReductionSystem R)

/-- Definition 3.1 (Section 3, line 122): `B` is a *weak Gröbner basis* of an ideal `I` over
`R[x₁, ..., xₙ]` iff `B` generates `I` and every polynomial in `I` reduces to `0` using `B`. -/
def IsWeakPolyGroebnerBasis (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  B ⊆ I ∧ Ideal.span B = I ∧ ∀ p ∈ I, PolyRedStar m sys B p 0

/-- Unfolding lemma for `IsWeakPolyGroebnerBasis`. -/
lemma isWeakPolyGroebnerBasis_def (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) :
    IsWeakPolyGroebnerBasis m sys B I =
      (B ⊆ I ∧ Ideal.span B = I ∧ ∀ p ∈ I, PolyRedStar m sys B p 0) := rfl

/-- Characterization of `IsWeakPolyGroebnerBasis`. -/
@[simp, grind =]
lemma isWeakPolyGroebnerBasis_iff {B : Set (MvPolynomial σ R)} {I : Ideal (MvPolynomial σ R)} :
    IsWeakPolyGroebnerBasis m sys B I ↔
      B ⊆ I ∧ Ideal.span B = I ∧ ∀ p ∈ I, PolyRedStar m sys B p 0 := Iff.rfl

/-- Definition 3.2 (Section 3, line 122): `B` is a *strong Gröbner basis* of an ideal `I` over
`R[x₁, ..., xₙ]` iff `B` is a weak Gröbner basis of `I`, every polynomial has a unique normal form
using `B`, and coset-equivalent polynomials modulo `I` share the same normal form. -/
def IsStrongPolyGroebnerBasis (B : Set (MvPolynomial σ R)) (I : Ideal (MvPolynomial σ R)) : Prop :=
  B ⊆ I ∧ Ideal.span B = I ∧ (∀ p ∈ I, PolyRedStar m sys B p 0) ∧
    (∀ p : MvPolynomial σ R, ∃! q : MvPolynomial σ R,
      PolyRedStar m sys B p q ∧ IsPolyNormalForm m sys B q) ∧
    (∀ p₁ p₂ : MvPolynomial σ R, p₁ - p₂ ∈ I → ∀ q₁ q₂ : MvPolynomial σ R,
      PolyRedStar m sys B p₁ q₁ → IsPolyNormalForm m sys B q₁ →
      PolyRedStar m sys B p₂ q₂ → IsPolyNormalForm m sys B q₂ → q₁ = q₂)

/-- Every strong polynomial Gröbner basis is a weak polynomial Gröbner basis. -/
theorem IsStrongPolyGroebnerBasis.isWeakPolyGroebnerBasis {B : Set (MvPolynomial σ R)}
    {I : Ideal (MvPolynomial σ R)} (h : IsStrongPolyGroebnerBasis m sys B I) :
    IsWeakPolyGroebnerBasis m sys B I :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Monomial divisibility on pairs `(c, t) : R × (σ →₀ ℕ)` (Section 3, line 124). -/
def MonomialDivides (m₁ m₂ : R × (σ →₀ ℕ)) : Prop :=
  m₁.1 ∣ m₂.1 ∧ m₁.2 ≤ m₂.2

/-- Minimal monomials $MinMon(M)$ of a set `M` of nonzero monomials `(c, t)` (Section 3,
line 124): monomials in `M` with nonzero coefficient that are minimal under divisibility. -/
def minMon (M : Set (R × (σ →₀ ℕ))) : Set (R × (σ →₀ ℕ)) :=
  {x ∈ M | x.1 ≠ 0 ∧ ∀ y ∈ M, y.1 ≠ 0 → MonomialDivides y x → MonomialDivides x y}

/-- Minimal terms $MinTerm(T)$ of a set `T` of terms (Section 3, line 125). -/
def minTerm (T : Set (σ →₀ ℕ)) : Set (σ →₀ ℕ) :=
  {t ∈ T | ∀ t' ∈ T, t' ≤ t → t' = t}

end PolyGroebnerDefs

/-- Section 3 (line 126): for any set of terms `T` over finitely many indeterminates, the set
`MinTerm(T)` of divisibility-minimal terms is finite (via Hilbert's Basis Theorem). -/
theorem finite_minTerm {σ : Type*} [Finite σ] (T : Set (σ →₀ ℕ)) : (minTerm T).Finite := by
  classical
  let φ : (σ →₀ ℕ) → MvPolynomial σ ℤ := fun t ↦ monomial t (1 : ℤ)
  let J : Ideal (MvPolynomial σ ℤ) := Ideal.span (φ '' minTerm T)
  obtain ⟨G₀, hG₀⟩ := IsNoetherian.noetherian J
  have hex : ∀ g : G₀, ∃ F_g : Finset (σ →₀ ℕ),
      (F_g : Set (σ →₀ ℕ)) ⊆ minTerm T ∧ g.1 ∈ Ideal.span (φ '' (F_g : Set (σ →₀ ℕ))) := by
    intro g
    have hgJ : g.1 ∈ J := hG₀ ▸ Ideal.subset_span g.2
    obtain ⟨U, hUsub, hgU⟩ := Submodule.mem_span_finite_of_mem_span hgJ
    have hex_pre : ∀ y : U, ∃ u ∈ minTerm T, φ u = y.1 := fun y ↦ hUsub y.2
    choose pre hpre_mem hpre_eq using hex_pre
    refine ⟨U.attach.image pre, ?_, Ideal.span_mono ?_ hgU⟩
    · intro u hu
      rcases Finset.mem_image.1 hu with ⟨y, _, rfl⟩
      exact hpre_mem y
    · intro y hy
      exact ⟨pre ⟨y, hy⟩, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_attach U _)),
        hpre_eq ⟨y, hy⟩⟩
  choose F_g hF_g_sub hF_g_mem using hex
  let F₀ : Finset (σ →₀ ℕ) := G₀.attach.biUnion F_g
  have hF₀_sub : (F₀ : Set (σ →₀ ℕ)) ⊆ minTerm T := by
    intro u hu
    simp only [F₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.mem_iUnion,
      exists_prop, true_and] at hu
    obtain ⟨g, hug⟩ := hu
    exact hF_g_sub g hug
  have hJ_eq : J = Ideal.span (φ '' (F₀ : Set (σ →₀ ℕ))) := by
    apply le_antisymm
    · rw [← hG₀, Ideal.span_le]
      intro g hg
      have hsub : (F_g ⟨g, hg⟩ : Set (σ →₀ ℕ)) ⊆ (F₀ : Set (σ →₀ ℕ)) := fun u hu ↦ by
        simp only [F₀, Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach, Set.mem_iUnion,
          exists_prop, true_and]
        exact ⟨⟨g, hg⟩, hu⟩
      exact Ideal.span_mono (Set.image_mono hsub) (hF_g_mem ⟨g, hg⟩)
    · exact Ideal.span_mono (Set.image_mono hF₀_sub)
  have hsub : minTerm T ⊆ (F₀ : Set (σ →₀ ℕ)) := by
    intro t ht
    have htJ : φ t ∈ Ideal.span (φ '' (F₀ : Set (σ →₀ ℕ))) :=
      hJ_eq ▸ Ideal.subset_span ⟨t, ht, rfl⟩
    obtain ⟨q, hq_supp, hq_eq⟩ :=
      (Finsupp.mem_span_image_iff_linearCombination (MvPolynomial σ ℤ)).1 htJ
    have hcoeff1 : (1 : ℤ) =
        ∑ u ∈ q.support, (q u * monomial u (1 : ℤ)).coeff t := by
      calc (1 : ℤ) = (φ t).coeff t := by simp [φ, MvPolynomial.coeff_monomial]
        _ = ((Finsupp.linearCombination (MvPolynomial σ ℤ) φ) q).coeff t := by rw [hq_eq]
        _ = ∑ u ∈ q.support, (q u * monomial u (1 : ℤ)).coeff t := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [smul_eq_mul]
    have hex_u : ∃ u ∈ q.support, (q u * monomial u (1 : ℤ)).coeff t ≠ 0 := by
      by_contra hnone
      push Not at hnone
      have h0 : (1 : ℤ) = 0 := hcoeff1.trans (Finset.sum_eq_zero hnone)
      exact one_ne_zero h0
    obtain ⟨u, hu_supp, hu_ne⟩ := hex_u
    have hule : u ≤ t := by
      by_contra hnot
      rw [MvPolynomial.coeff_mul_monomial'] at hu_ne
      simp [hnot] at hu_ne
    have huF₀ : u ∈ (F₀ : Set (σ →₀ ℕ)) := hq_supp hu_supp
    have hut : u = t := ht.2 u (hF₀_sub huF₀).1 hule
    exact hut ▸ huF₀
  exact F₀.finite_toSet.subset hsub

end Papers.arxiv_2306_09602
