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

public import Papers.arxiv_2306_09602.PolyReduction

/-!
# Critical Pairs (G-Polynomials and M-Polynomials)

Formalizes Section 6 ("An Algorithm for Computing a Gröbner Basis", Subsection 6.1 and
Theorems 6.1–6.2) of Kapur and Narendran (`arXiv:2306.09602`):

- `lcmTerm`, `cofactorTerm`: least common multiple $t = \mathrm{lcm}(HT(p_1), \dots, HT(p_j))$
  of head terms of a finite set $F$ and cofactors $s_i = t / HT(p_i)$.
- `IsGPolyOfFinset`, `IsGPoly`, `HasGPolyRedStarZero`: G-polynomials
  $q_i = \sum_{r=1}^j h_{i,r} s_r p_r$ formed from representations
  $g_i = \sum_{r=1}^j h_{i,r} HC(p_r)$ of elements of
  $\mathrm{Gr\ddot{o}bner}(\{HC(p_1), \dots, HC(p_j)\})$ (Subsection 6.1).
- `headCoeffSyzygySubmodule`, `IsMPolyOfFinset`, `IsMPoly`: M-polynomials
  $q_i = \sum_{r=1}^j b_{i,r} s_r p_r$ formed from a generating set of the homogeneous linear
  syzygy module $M = \{\langle a_1, \dots, a_j \rangle \mid \sum_{r=1}^j a_r HC(p_r) = 0\}$
  (Subsection 6.1).
- **Theorem 6.1** (`weakPolyGroebnerBasis_of_criticalPairs_exists`,
  `weakPolyGroebnerBasis_of_criticalPairs`, and head-coefficient criterion
  `weakPolyGroebnerBasis_of_headCoeffRed`): if every G-polynomial (for some choice of
  representation) and every M-polynomial of $B$ reduces to $0$ using $B$, then every polynomial in
  $(B)$ reduces to $0$ using $B$, so $B$ is a weak Gröbner basis of $(B)$.
- **Theorem 6.2** (`strongPolyGroebnerBasis_of_criticalPairs_exists`,
  `strongPolyGroebnerBasis_of_criticalPairs`, and `strongPolyGroebnerBasis_of_headCoeffStrong`):
  under the hypotheses of Theorem 6.1, if `Gröbner` yields strong Gröbner bases on $R$, then $B$
  is a strong Gröbner basis of $(B)$.

## Main declarations

- `Papers.arxiv_2306_09602.IsGPoly`: G-polynomial predicate on `B`.
- `Papers.arxiv_2306_09602.HasGPolyRedStarZero`: single-representation G-polynomial reduction
  predicate from `B` using `B'`.
- `Papers.arxiv_2306_09602.headCoeffSyzygySubmodule`: linear syzygy module of head coefficients.
- `Papers.arxiv_2306_09602.IsMPoly`: M-polynomial predicate on `B`.
- `Papers.arxiv_2306_09602.weakPolyGroebnerBasis_of_headCoeffRed`: head-coefficient reduction
  criterion for weak polynomial Gröbner bases.
- `Papers.arxiv_2306_09602.weakPolyGroebnerBasis_of_criticalPairs_exists` and
  `Papers.arxiv_2306_09602.weakPolyGroebnerBasis_of_criticalPairs`: Theorem 6.1.
- `Papers.arxiv_2306_09602.strongPolyGroebnerBasis_of_headCoeffStrong`: head-coefficient strong
  criterion for strong polynomial Gröbner bases.
- `Papers.arxiv_2306_09602.strongPolyGroebnerBasis_of_criticalPairs_exists` and
  `Papers.arxiv_2306_09602.strongPolyGroebnerBasis_of_criticalPairs`: Theorem 6.2.

## Source correspondence

Corresponds to Section 6 of `main.tex` (lines 170–200).
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section CriticalPairDefs

variable {σ R : Type*} [CommRing R] (m : MonomialOrder σ)

/-- Least common multiple `t = lcm(HT(p₁), ..., HT(pⱼ))` of head terms of a finite set `F`
(Subsection 6.1, line 184). -/
noncomputable def lcmTerm (F : Finset (MvPolynomial σ R)) : σ →₀ ℕ :=
  F.sup (ht m)

/-- Cofactor term `s_p = lcmTerm m F - HT(p)` satisfying `s_p + HT(p) = lcmTerm m F` for `p ∈ F`
(Subsection 6.1, line 184). -/
noncomputable def cofactorTerm (F : Finset (MvPolynomial σ R)) (p : MvPolynomial σ R) : σ →₀ ℕ :=
  lcmTerm m F - ht m p

lemma ht_le_lcmTerm {F : Finset (MvPolynomial σ R)} {p : MvPolynomial σ R} (hp : p ∈ F) :
    ht m p ≤ lcmTerm m F :=
  Finset.le_sup hp

lemma cofactorTerm_add_ht {F : Finset (MvPolynomial σ R)} {p : MvPolynomial σ R} (hp : p ∈ F) :
    cofactorTerm m F p + ht m p = lcmTerm m F :=
  tsub_add_cancel_of_le (ht_le_lcmTerm m hp)

/-- `q` is a **G-polynomial** of a finite set `F` with respect to `oracle` (Subsection 6.1,
line 186): `g ∈ Gröbner({HC(p) | p ∈ F})`, `g = ∑ p : F, h p * HC(p)`, and
`q = ∑ p : F, h p * s_p * p`. -/
def IsGPolyOfFinset {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys)
    (F : Finset (MvPolynomial σ R)) (q : MvPolynomial σ R) : Prop :=
  ∃ (g : R) (h : F → R),
    (by classical exact g ∈ oracle.groebner (F.image (hc m))) ∧
    g = ∑ p : F, h p * hc m p.1 ∧
    q = ∑ p : F, monomial (cofactorTerm m F p.1) (h p) * p.1

/-- `q` is a **G-polynomial** of `B` (Subsection 6.1, line 191) if `q` is a G-polynomial of some
finite subset `F ⊆ B` of nonzero polynomials. -/
def IsGPoly {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys)
    (B : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) : Prop :=
  ∃ F : Finset (MvPolynomial σ R),
    (F : Set (MvPolynomial σ R)) ⊆ B ∧ (∀ p ∈ F, p ≠ 0) ∧ IsGPolyOfFinset m oracle F q

/-- Single-representation G-polynomial reduction condition (Subsection 6.1, lines 172 and 186):
for every finite subset `F ⊆ B` of nonzero polynomials and every `g ∈ Gröbner({HC(p) | p ∈ F})`,
there exists a representation `g = ∑ p : F, h p * HC(p)` whose resulting G-polynomial
`∑ p : F, h p * s_p * p` reduces to `0` using `B'`. -/
def HasGPolyRedStarZero {sys : ReductionSystem R} (oracle : WeakGroebnerOracle sys)
    (B B' : Set (MvPolynomial σ R)) : Prop :=
  ∀ (F : Finset (MvPolynomial σ R)),
    (F : Set (MvPolynomial σ R)) ⊆ B → (∀ p ∈ F, p ≠ 0) →
    ∀ g ∈ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F),
      ∃ h : F → R, g = ∑ p : F, h p * hc m p.1 ∧
        PolyRedStar m sys B' (∑ p : F, monomial (cofactorTerm m F p.1) (h p) * p.1) 0

private lemma exists_coeff_sum_of_mem_span_image_hc {dec : DecidableEq R}
    {F : Finset (MvPolynomial σ R)} {c : R}
    (hc_span : c ∈ Ideal.span ((@Finset.image _ _ dec (hc m) F : Finset R) : Set R)) :
    ∃ k : F → R, ∑ b : F, k b * hc m b.1 = c := by
  classical
  let img : Finset R := @Finset.image _ _ dec (hc m) F
  change c ∈ Ideal.span (img : Set R) at hc_span
  obtain ⟨r, hr⟩ :=
    (Finsupp.mem_span_iff_linearCombination R (img : Set R) c).1 hc_span
  have hex_b : ∀ y : (img : Set R), ∃ b : F, hc m b.1 = y.1 := by
    intro y
    rcases Finset.mem_image.1 (Finset.mem_coe.1 y.2) with ⟨b, hbF, hby⟩
    exact ⟨⟨b, hbF⟩, hby⟩
  choose b_of hb_of using hex_b
  refine ⟨fun b ↦ ∑ y : (img : Set R), if b_of y = b then r y else 0, ?_⟩
  rw [← hr, Finsupp.linearCombination_apply, Finsupp.sum_fintype r _ (fun _ ↦ by simp)]
  have h1 : (∑ y : (img : Set R), r y • y.1) =
      ∑ y : (img : Set R), ∑ b : F, (if b_of y = b then r y else 0) * hc m b.1 := by
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [smul_eq_mul, hb_of y]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_mul]

/-- If every G-polynomial of `B` reduces to `0` using `B'`, then `HasGPolyRedStarZero` holds
for `(B, B')`. -/
lemma hasGPolyRedStarZero_of_forall_isGPoly {sys : ReductionSystem R}
    {oracle : WeakGroebnerOracle sys} {B B' : Set (MvPolynomial σ R)}
    (hG : ∀ q : MvPolynomial σ R, IsGPoly m oracle B q → PolyRedStar m sys B' q 0) :
    HasGPolyRedStarZero m oracle B B' := by
  intro F hFB hFnz g hgG
  have hg_span : g ∈ Ideal.span
      ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R) :=
    (oracle.isWeakGroebnerBasis _).1 hgG
  obtain ⟨h, hh⟩ := exists_coeff_sum_of_mem_span_image_hc m hg_span
  let q := ∑ p : F, monomial (cofactorTerm m F p.1) (h p) * p.1
  have hqG : IsGPoly m oracle B q := by
    refine ⟨F, hFB, hFnz, g, h, ?_, hh.symm, rfl⟩
    convert hgG
  exact ⟨h, hh.symm, hG q hqG⟩

/-- The syzygy module `M = {⟨a₁, ..., aⱼ⟩ | ∑ aᵢ * HC(pᵢ) = 0}` of head coefficients of `F`
(Subsection 6.1, line 187). -/
noncomputable def headCoeffSyzygySubmodule (F : Finset (MvPolynomial σ R)) :
    Submodule R (F → R) where
  carrier := {a : F → R | ∑ p : F, a p * hc m p.1 = 0}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb, add_zero]
  smul_mem' r {a} ha := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at ha ⊢
    rw [ha, mul_zero]

/-- `q` is an **M-polynomial** of `F` with respect to a generating set `A_F` of
`headCoeffSyzygySubmodule m F` (Subsection 6.1, lines 188–189): `q = ∑ p : F, b p * s_p * p` for
some `b ∈ A_F`. -/
def IsMPolyOfFinset (F : Finset (MvPolynomial σ R)) (A_F : Set (F → R))
    (q : MvPolynomial σ R) : Prop :=
  ∃ b ∈ A_F, q = ∑ p : F, monomial (cofactorTerm m F p.1) (b p) * p.1

/-- `q` is an **M-polynomial** of `B` (Subsection 6.1, line 191) if `q` is an M-polynomial of some
finite subset `F ⊆ B` of nonzero polynomials. -/
def IsMPoly (syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R))
    (B : Set (MvPolynomial σ R)) (q : MvPolynomial σ R) : Prop :=
  ∃ F : Finset (MvPolynomial σ R),
    (F : Set (MvPolynomial σ R)) ⊆ B ∧ (∀ p ∈ F, p ≠ 0) ∧ IsMPolyOfFinset m F (syzGen F) q

lemma coeff_sum_cofactor_eq {F : Finset (MvPolynomial σ R)} (c : F → R) :
    (∑ p : F, monomial (cofactorTerm m F p.1) (c p) * p.1).coeff (lcmTerm m F) =
      ∑ p : F, c p * hc m p.1 := by
  rw [MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have ht_eq : lcmTerm m F = cofactorTerm m F p.1 + ht m p.1 :=
    (cofactorTerm_add_ht m p.2).symm
  conv_lhs => arg 2; rw [ht_eq]
  rw [MvPolynomial.coeff_monomial_mul, coeff_ht]

private lemma mem_finset_sum_support {ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial σ R) {u : σ →₀ ℕ}
    (hu : u ∈ (∑ i ∈ s, g i).support) : ∃ i ∈ s, u ∈ (g i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at hu
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha] at hu
    rcases Finset.mem_union.1 (Finsupp.support_add hu) with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨i, his, hi⟩ := ih h2
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

private lemma degree_monomial_mul_le (e : σ →₀ ℕ) (c : R) (p : MvPolynomial σ R) :
    m.degree (monomial e c * p) ≼[m] e + ht m p := by
  classical
  have hmon : m.degree (monomial e c) ≤ e := by
    rw [m.degree_monomial]
    split_ifs
    · exact zero_le
    · exact le_rfl
  exact le_trans m.degree_mul_le (m.toSyn_monotone (add_le_add_left hmon _))

lemma support_sum_cofactor_le_lcmTerm {F : Finset (MvPolynomial σ R)} (c : F → R)
    {u : σ →₀ ℕ} (hu : u ∈ (∑ p : F, monomial (cofactorTerm m F p.1) (c p) * p.1).support) :
    u ≼[m] lcmTerm m F := by
  classical
  obtain ⟨p, _, hup⟩ := mem_finset_sum_support Finset.univ _ hu
  exact (m.le_degree hup).trans
    ((degree_monomial_mul_le m (cofactorTerm m F p.1) (c p) p.1).trans_eq
      (congrArg m.toSyn (cofactorTerm_add_ht m p.2)))

/-- Leading-monomial property of G-polynomials (Subsection 6.1, line 186): when `g ≠ 0`, the
head monomial of `q` is `g • lcmTerm m F`. -/
lemma ht_hc_of_sum_cofactor_ne_zero {F : Finset (MvPolynomial σ R)} (c : F → R)
    {g : R} (hg0 : g ≠ 0) (hg_eq : g = ∑ p : F, c p * hc m p.1) :
    let q := ∑ p : F, monomial (cofactorTerm m F p.1) (c p) * p.1
    q ≠ 0 ∧ ht m q = lcmTerm m F ∧ hc m q = g := by
  intro q
  have hcoeff : q.coeff (lcmTerm m F) = g := by
    rw [coeff_sum_cofactor_eq, ← hg_eq]
  have hq0 : q ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff
    exact hg0 hcoeff.symm
  have ht_supp : lcmTerm m F ∈ q.support := MvPolynomial.mem_support_iff.2 (hcoeff ▸ hg0)
  have ht_eq : ht m q = lcmTerm m F := by
    refine m.toSyn.injective (le_antisymm ?_ (le_ht m ht_supp))
    exact support_sum_cofactor_le_lcmTerm m c (ht_mem_support m hq0)
  refine ⟨hq0, ht_eq, ?_⟩
  rw [← coeff_ht m, ht_eq, hcoeff]

/-- Cancellation property of M-polynomials (Subsection 6.1, line 190): every term in the
support of an M-polynomial is strictly smaller than `lcmTerm m F` in the monomial order `m`. -/
lemma support_lt_lcmTerm_of_syzygy {F : Finset (MvPolynomial σ R)} {b : F → R}
    (hb : b ∈ headCoeffSyzygySubmodule m F) {u : σ →₀ ℕ}
    (hu : u ∈ (∑ p : F, monomial (cofactorTerm m F p.1) (b p) * p.1).support) :
    u ≺[m] lcmTerm m F := by
  refine lt_of_le_of_ne (support_sum_cofactor_le_lcmTerm m b hu) fun heq ↦ ?_
  have hut : u = lcmTerm m F := m.toSyn.injective heq
  subst hut
  rw [MvPolynomial.mem_support_iff, coeff_sum_cofactor_eq, hb] at hu
  exact hu rfl

end CriticalPairDefs

section CriticalPairTheorems

variable {σ R : Type*} [CommRing R]

private lemma mem_support_sub {p q : MvPolynomial σ R} {u : σ →₀ ℕ}
    (hu : u ∈ (p - q).support) : u ∈ p.support ∨ u ∈ q.support := by
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply] at hu
  by_cases hp : p.coeff u = 0
  · right
    rw [MvPolynomial.mem_support_iff]
    intro hq
    exact hu (by simp [hp, hq])
  · left
    exact MvPolynomial.mem_support_iff.2 hp

private lemma mem_support_add {p q : MvPolynomial σ R} {u : σ →₀ ℕ}
    (hu : u ∈ (p + q).support) : u ∈ p.support ∨ u ∈ q.support := by
  rw [MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hu
  by_cases hp : p.coeff u = 0
  · right
    rw [MvPolynomial.mem_support_iff]
    intro hq
    exact hu (by simp [hp, hq])
  · left
    exact MvPolynomial.mem_support_iff.2 hp

private structure RepItem (σ₀ R₀ : Type*) [CommRing R₀] where
  coeff : R₀
  exp : σ₀ →₀ ℕ
  poly : MvPolynomial σ₀ R₀

private noncomputable def evalRep (L : List (RepItem σ R)) : MvPolynomial σ R :=
  (L.map fun x ↦ monomial x.exp x.coeff * x.poly).sum

private lemma evalRep_flatMap {α : Type*} (l : List α) (f : α → List (RepItem σ R)) :
    evalRep (l.flatMap f) = (l.map fun x ↦ evalRep (f x)).sum := by
  induction l with
  | nil => simp [evalRep]
  | cons x xs ih =>
    simp only [evalRep, List.flatMap_cons, List.map_append, List.sum_append] at ih ⊢
    rw [ih, List.map_cons, List.sum_cons]

private lemma sum_map_mul_left {α : Type*} (l : List α) (a : MvPolynomial σ R)
    (f : α → MvPolynomial σ R) :
    (l.map fun x ↦ a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih, mul_add]

private lemma evalRep_filter_partition (p : RepItem σ R → Bool) (l : List (RepItem σ R)) :
    evalRep l = evalRep (l.filter p) + evalRep (l.filter fun x ↦ !p x) := by
  induction l with
  | nil => simp [evalRep]
  | cons x xs ih =>
    simp only [List.filter_cons, evalRep, List.map_cons, List.sum_cons] at ih ⊢
    cases p x <;> simp [ih] <;> abel

private def ValidRep (B : Set (MvPolynomial σ R)) (L : List (RepItem σ R)) : Prop :=
  ∀ x ∈ L, x.coeff ≠ 0 ∧ x.poly ∈ B ∧ x.poly ≠ 0

private noncomputable def repDegree (m : MonomialOrder σ) (L : List (RepItem σ R)) : m.syn :=
  L.foldr (fun x acc ↦ max (m.toSyn (x.exp + ht m x.poly)) acc) (m.toSyn (0 : σ →₀ ℕ))

private lemma le_repDegree_of_mem (m : MonomialOrder σ) {L : List (RepItem σ R)}
    {x : RepItem σ R} (hx : x ∈ L) :
    m.toSyn (x.exp + ht m x.poly) ≤ repDegree m L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
    simp only [repDegree, List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hys
    · exact le_max_left _ _
    · exact (ih hys).trans (le_max_right _ _)

private lemma repDegree_lt_of_forall_lt (m : MonomialOrder σ) {L : List (RepItem σ R)}
    (hne : L ≠ []) {D : m.syn} (hlt : ∀ x ∈ L, m.toSyn (x.exp + ht m x.poly) < D) :
    repDegree m L < D := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
    simp only [repDegree, List.foldr_cons]
    refine max_lt (hlt y (List.mem_cons_self ..)) ?_
    rcases eq_or_ne ys [] with rfl | hys
    · simp only [List.foldr_nil]
      exact lt_of_le_of_lt (m.toSyn_monotone zero_le) (hlt y (List.mem_cons_self ..))
    · exact ih hys fun x hx ↦ hlt x (List.mem_cons_of_mem y hx)

private lemma repDegree_le_of_forall_le (m : MonomialOrder σ) {L : List (RepItem σ R)}
    (hne : L ≠ []) {D : m.syn} (hle : ∀ x ∈ L, m.toSyn (x.exp + ht m x.poly) ≤ D) :
    repDegree m L ≤ D := by
  induction L with
  | nil => exact False.elim (hne rfl)
  | cons y ys ih =>
    simp only [repDegree, List.foldr_cons]
    refine max_le (hle y (List.mem_cons_self ..)) ?_
    rcases eq_or_ne ys [] with rfl | hys
    · simp only [List.foldr_nil]
      exact (m.toSyn_monotone zero_le).trans (hle y (List.mem_cons_self ..))
    · exact ih hys fun x hx ↦ hle x (List.mem_cons_of_mem y hx)

private lemma support_evalRep_le_repDegree (m : MonomialOrder σ) {L : List (RepItem σ R)}
    {u : σ →₀ ℕ} (hu : u ∈ (evalRep L).support) : m.toSyn u ≤ repDegree m L := by
  classical
  induction L generalizing u with
  | nil => simp [evalRep] at hu
  | cons y ys ih =>
    simp only [evalRep, List.map_cons, List.sum_cons] at hu
    rcases mem_support_add hu with hy | hys
    · exact ((m.le_degree hy).trans (degree_monomial_mul_le m y.exp y.coeff y.poly)).trans
        (le_repDegree_of_mem m (List.mem_cons_self ..))
    · exact (ih hys).trans (le_max_right _ _)

private lemma exists_validRep_of_mem_span {B : Set (MvPolynomial σ R)} {f : MvPolynomial σ R}
    (hf : f ∈ Ideal.span B) :
    ∃ L : List (RepItem σ R), ValidRep B L ∧ evalRep L = f := by
  classical
  rcases subsingleton_or_nontrivial R with hsub | _
  · exact ⟨[], (by intro _ h; cases h), by simp [evalRep, Subsingleton.elim f 0]⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · intro p hpB
    rcases eq_or_ne p 0 with rfl | hp0
    · exact ⟨[], (by intro _ h; cases h), by simp [evalRep]⟩
    · refine ⟨[⟨1, 0, p⟩], ?_, by simp [evalRep]⟩
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact ⟨one_ne_zero, hpB, hp0⟩
  · exact ⟨[], (by intro _ h; cases h), by simp [evalRep]⟩
  · rintro p q _ _ ⟨L₁, hV₁, hE₁⟩ ⟨L₂, hV₂, hE₂⟩
    refine ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.1 hx).elim (hV₁ x) (hV₂ x), ?_⟩
    simp only [evalRep, List.map_append, List.sum_append]
    rw [← evalRep, ← evalRep, hE₁, hE₂]
  · rintro r p _ ⟨L, hV, hE⟩
    let stepFn : RepItem σ R → (σ →₀ ℕ) → List (RepItem σ R) := fun x e ↦
      if r.coeff e * x.coeff ≠ 0 then [⟨r.coeff e * x.coeff, e + x.exp, x.poly⟩] else []
    let L' : List (RepItem σ R) := L.flatMap fun x ↦ r.support.toList.flatMap (stepFn x)
    refine ⟨L', ?_, ?_⟩
    · intro y hy
      simp only [L', List.mem_flatMap, Finset.mem_toList] at hy
      rcases hy with ⟨x, hxL, e, _, hmem⟩
      dsimp only [stepFn] at hmem
      split_ifs at hmem with h0
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨h0, (hV x hxL).2⟩
      · simp at hmem
    · have hterm : ∀ x : RepItem σ R,
          evalRep (r.support.toList.flatMap (stepFn x)) =
            r * (monomial x.exp x.coeff * x.poly) := by
        intro x
        rw [evalRep_flatMap]
        have hmap : r.support.toList.map (fun e ↦ evalRep (stepFn x e)) =
            r.support.toList.map
              (fun e ↦ monomial e (r.coeff e) * (monomial x.exp x.coeff * x.poly)) := by
          refine List.map_congr_left fun e _ ↦ ?_
          dsimp only [stepFn]
          split_ifs with h0
          · simp [evalRep, ← mul_assoc, MvPolynomial.monomial_mul_monomial]
          · push Not at h0
            simp [evalRep, ← mul_assoc, MvPolynomial.monomial_mul_monomial, h0]
        rw [hmap, Finset.sum_map_toList, ← Finset.sum_mul, ← r.as_sum]
      calc evalRep L'
          = (L.map fun x ↦ r * (monomial x.exp x.coeff * x.poly)).sum := by
            rw [evalRep_flatMap]; congr 1; exact List.map_congr_left fun x _ ↦ hterm x
        _ = r * evalRep L := sum_map_mul_left L r _
        _ = r • p := by rw [hE, smul_eq_mul]

private lemma scale_shift_validRep (m : MonomialOrder σ) {B : Set (MvPolynomial σ R)}
    (c : R) (w : σ →₀ ℕ) {L : List (RepItem σ R)} (hV : ValidRep B L) :
    ∃ L' : List (RepItem σ R),
      ValidRep B L' ∧
      evalRep L' = monomial w c * evalRep L ∧
      (L' ≠ [] → L ≠ [] ∧ repDegree m L' ≤ m.toSyn w + repDegree m L) := by
  classical
  let scaleFn : RepItem σ R → List (RepItem σ R) := fun x ↦
    if c * x.coeff ≠ 0 then [⟨c * x.coeff, w + x.exp, x.poly⟩] else []
  let L' : List (RepItem σ R) := L.flatMap scaleFn
  refine ⟨L', ?_, ?_, ?_⟩
  · intro y hy
    simp only [L', List.mem_flatMap] at hy
    rcases hy with ⟨x, hxL, hmem⟩
    dsimp only [scaleFn] at hmem
    split_ifs at hmem with h0
    · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨h0, (hV x hxL).2⟩
    · simp at hmem
  · rw [evalRep_flatMap]
    have hmap : L.map (fun x ↦ evalRep (scaleFn x)) =
        L.map fun x ↦ monomial w c * (monomial x.exp x.coeff * x.poly) := by
      refine List.map_congr_left fun x _ ↦ ?_
      dsimp only [scaleFn]
      split_ifs with h0
      · simp [evalRep, ← mul_assoc, MvPolynomial.monomial_mul_monomial]
      · push Not at h0
        simp [evalRep, ← mul_assoc, MvPolynomial.monomial_mul_monomial, h0]
    rw [hmap, sum_map_mul_left]
    rfl
  · intro hne
    refine ⟨fun hL0 ↦ by subst hL0; simp [L'] at hne, ?_⟩
    refine repDegree_le_of_forall_le m hne fun y hy ↦ ?_
    simp only [L', List.mem_flatMap] at hy
    rcases hy with ⟨x, hxL, hmem⟩
    dsimp only [scaleFn] at hmem
    split_ifs at hmem with h0
    · simp only [List.mem_singleton] at hmem; subst hmem
      rw [add_assoc, map_add]
      exact add_le_add_right (le_repDegree_of_mem m hxL) _
    · simp at hmem

variable (m : MonomialOrder σ) (sys : ReductionSystem R)

private lemma exists_validRep_of_polyRedStar_zero {B : Set (MvPolynomial σ R)}
    {q : MvPolynomial σ R} (hq : PolyRedStar m sys B q 0) :
    ∃ L : List (RepItem σ R),
      ValidRep B L ∧
      evalRep L = q ∧
      (L ≠ [] → repDegree m L ≤ m.toSyn (ht m q)) := by
  classical
  induction hq using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], (by intro _ h; cases h), by simp [evalRep], fun h ↦ False.elim (h rfl)⟩
  | @head q₁ q₂ hstep hrest ih =>
    obtain ⟨L₂, hV₂, hE₂, hD₂⟩ := ih
    obtain ⟨F, hFB, _, hnz, t, htsupp, hle, _, k, _, _, hq₂⟩ := hstep
    have ht_le_q₁ : t ≼[m] ht m q₁ := le_ht m htsupp
    let itemFn : F → List (RepItem σ R) := fun f ↦
      if k f ≠ 0 then [⟨k f, t - ht m f.1, f.1⟩] else []
    let L₁ : List (RepItem σ R) := F.attach.toList.flatMap itemFn
    have hL₁_valid : ValidRep B L₁ := by
      intro x hx
      simp only [L₁, List.mem_flatMap, Finset.mem_toList] at hx
      rcases hx with ⟨f, _, hmem⟩
      dsimp only [itemFn] at hmem
      split_ifs at hmem with h0
      · simp only [List.mem_singleton] at hmem; subst hmem; exact ⟨h0, hFB f.2, hnz f.1 f.2⟩
      · simp at hmem
    have hL₁_eval : evalRep L₁ = ∑ f : F, monomial (t - ht m f.1) (k f) * f.1 := by
      rw [evalRep_flatMap]
      have hmap : F.attach.toList.map (fun f ↦ evalRep (itemFn f)) =
          F.attach.toList.map fun f ↦ monomial (t - ht m f.1) (k f) * f.1 := by
        refine List.map_congr_left fun f _ ↦ ?_
        dsimp only [itemFn]
        split_ifs with h0
        · simp [evalRep]
        · push Not at h0; simp [evalRep, h0]
      rw [hmap, Finset.sum_map_toList]
      rfl
    have hL₁_deg : L₁ ≠ [] → repDegree m L₁ ≤ m.toSyn (ht m q₁) := by
      intro hne
      refine repDegree_le_of_forall_le m hne fun x hx ↦ ?_
      simp only [L₁, List.mem_flatMap, Finset.mem_toList] at hx
      rcases hx with ⟨f, _, hmem⟩
      dsimp only [itemFn] at hmem
      split_ifs at hmem with h0
      · simp only [List.mem_singleton] at hmem; subst hmem
        rw [tsub_add_cancel_of_le (hle f.1 f.2)]; exact ht_le_q₁
      · simp at hmem
    have hq₂_le_q₁ : ht m q₂ ≼[m] ht m q₁ := by
      rcases eq_or_ne q₂ 0 with rfl | hq₂0
      · simp
      · have hsupp := ht_mem_support m hq₂0
        conv_lhs at hsupp => rw [hq₂]
        rcases mem_support_sub hsupp with hq1s | hsums
        · exact le_ht m hq1s
        · rw [← hL₁_eval] at hsums
          exact (support_evalRep_le_repDegree m hsums).trans
            (hL₁_deg (by intro hempty; simp [hempty, evalRep] at hsums))
    refine ⟨L₁ ++ L₂, fun x hx ↦ (List.mem_append.1 hx).elim (hL₁_valid x) (hV₂ x), ?_, ?_⟩
    · simp only [evalRep, List.map_append, List.sum_append] at hL₁_eval hE₂ ⊢
      rw [hL₁_eval, hE₂, hq₂]
      ring
    · intro hne
      rcases eq_or_ne L₁ [] with h1 | h1
      · simp only [h1, List.nil_append] at hne ⊢
        exact (hD₂ hne).trans hq₂_le_q₁
      · rcases eq_or_ne L₂ [] with h2 | h2
        · simp only [h2, List.append_nil]; exact hL₁_deg h1
        · refine repDegree_le_of_forall_le m hne fun x hx ↦ ?_
          rcases List.mem_append.1 hx with hx1 | hx2
          · exact (le_repDegree_of_mem m hx1).trans (hL₁_deg h1)
          · exact (le_repDegree_of_mem m hx2).trans ((hD₂ h2).trans hq₂_le_q₁)

private lemma polyRedFinset_sub_ht_le {F₁ : Finset (MvPolynomial σ R)}
    {u₁ u₂ : MvPolynomial σ R} {w₁ : σ →₀ ℕ} {k₁ : F₁ → R}
    (hF₁le : ∀ f ∈ F₁, ht m f ≤ w₁)
    (hu₂_eq : u₂ = u₁ - ∑ f : F₁, monomial (w₁ - ht m f.1) (k₁ f) * f.1)
    (hw₁_le : w₁ ≼[m] ht m u₁) (hu₂_ne : u₂ ≠ 0) :
    ht m u₂ ≼[m] ht m u₁ := by
  classical
  have hsupp := ht_mem_support m hu₂_ne
  conv_lhs at hsupp => rw [hu₂_eq]
  rcases mem_support_sub hsupp with h1 | h2
  · exact le_ht m h1
  · obtain ⟨f, _, hfp⟩ := mem_finset_sum_support Finset.univ _ h2
    have hdeg := (degree_monomial_mul_le m (w₁ - ht m f.1) (k₁ f) f.1).trans_eq
      (congrArg m.toSyn (tsub_add_cancel_of_le (hF₁le f.1 f.2)))
    exact (m.le_degree hfp).trans (hdeg.trans hw₁_le)

private lemma polyRedFinset_ht_hc_eq_of_ne {F₁ : Finset (MvPolynomial σ R)}
    {u₁ u₂ : MvPolynomial σ R} {w₁ : σ →₀ ℕ} {k₁ : F₁ → R}
    (hu₁ : u₁ ≠ 0) (hw₁supp : w₁ ∈ u₁.support) (hw₁_ht : w₁ ≠ ht m u₁)
    (hF₁le : ∀ f ∈ F₁, ht m f ≤ w₁)
    (hu₂_eq : u₂ = u₁ - ∑ f : F₁, monomial (w₁ - ht m f.1) (k₁ f) * f.1) :
    u₂ ≠ 0 ∧ ht m u₂ = ht m u₁ ∧ hc m u₂ = hc m u₁ := by
  classical
  have hw₁_lt : w₁ ≺[m] ht m u₁ :=
    lt_of_le_of_ne (le_ht m hw₁supp) fun heq ↦ hw₁_ht (m.toSyn.injective heq)
  have hcoeff_ht : u₂.coeff (ht m u₁) = hc m u₁ := by
    rw [← coeff_ht m]
    exact coeff_eq_of_polyRedFinset_of_gt m hw₁_lt ⟨k₁, hF₁le, hu₂_eq⟩
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff_ht
    exact (hc_ne_zero_iff m).2 hu₁ hcoeff_ht.symm
  have hu₂_ht : ht m u₂ = ht m u₁ := m.toSyn.injective <| le_antisymm
    (polyRedFinset_sub_ht_le m hF₁le hu₂_eq hw₁_lt.le hu₂_ne)
    (le_ht m (MvPolynomial.mem_support_iff.2 (hcoeff_ht ▸ (hc_ne_zero_iff m).2 hu₁)))
  exact ⟨hu₂_ne, hu₂_ht, by rw [← coeff_ht m, hu₂_ht, hcoeff_ht]⟩

/-- If a nonzero polynomial `u` reduces to `0` using `B`, then its head coefficient `HC(u)`
reduces in one step by `{HC(b) | b ∈ F_u}` for some finite subset `F_u ⊆ B` of nonzero
polynomials with `HT(b) ≤ HT(u)`. -/
lemma exists_redFinset_hc_of_polyRedStar_zero {B : Set (MvPolynomial σ R)}
    {u : MvPolynomial σ R} (hu0 : PolyRedStar m sys B u 0) (hune : u ≠ 0) :
    ∃ F_u : Finset (MvPolynomial σ R),
      (F_u : Set (MvPolynomial σ R)) ⊆ B ∧
      (∀ b ∈ F_u, b ≠ 0) ∧
      (∀ b ∈ F_u, ht m b ≤ ht m u) ∧
      ∃ d_u : R,
        sys.redFinset (@Finset.image _ _ (Classical.decEq R) (hc m) F_u) (hc m u) d_u := by
  classical
  induction hu0 using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hune rfl)
  | @head u₁ u₂ hstep₁ hrest₁ ih₁ =>
    obtain ⟨F₁, hF₁B, _, hF₁nz, w₁, hw₁supp, hF₁le, d₁', k₁, hred₁, _, hu₂_eq⟩ := hstep₁
    by_cases hw₁_ht : w₁ = ht m u₁
    · subst hw₁_ht; rw [coeff_ht] at hred₁; exact ⟨F₁, hF₁B, hF₁nz, hF₁le, d₁', hred₁⟩
    · obtain ⟨hu₂_ne, hu₂_ht, hu₂_hc⟩ :=
        polyRedFinset_ht_hc_eq_of_ne m hune hw₁supp hw₁_ht hF₁le hu₂_eq
      obtain ⟨F_u, hFuB, hFunz, hFule, d_u, hred_u⟩ := ih₁ hu₂_ne
      rw [hu₂_ht] at hFule; rw [hu₂_hc] at hred_u
      exact ⟨F_u, hFuB, hFunz, hFule, d_u, hred_u⟩

/-- If `HasGPolyRedStarZero m oracle B B'` holds and `c` reduces in one step using a finite
subset `S₀ ⊆ Gröbner({HC(p) | p ∈ F})` for `F ⊆ B` of nonzero polynomials, then `c` reduces
in one step using `{HC(b) | b ∈ F'}` for some finite `F' ⊆ B'` of nonzero polynomials with
`HT(b) ≤ lcmTerm m F`. -/
lemma exists_redFinset_hc_of_redFinset_groebner
    {oracle : WeakGroebnerOracle sys}
    {B B' : Set (MvPolynomial σ R)}
    (hG : HasGPolyRedStarZero m oracle B B')
    {F : Finset (MvPolynomial σ R)}
    (hF_sub : (F : Set (MvPolynomial σ R)) ⊆ B) (hF_nz : ∀ p ∈ F, p ≠ 0)
    {S₀ : Finset R}
    (hS₀G : (S₀ : Set R) ⊆ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F))
    {c d₀ : R} (hred₀ : sys.redFinset S₀ c d₀) :
    ∃ F' : Finset (MvPolynomial σ R),
      (F' : Set (MvPolynomial σ R)) ⊆ B' ∧
      (∀ b ∈ F', b ≠ 0) ∧
      (∀ b ∈ F', ht m b ≤ lcmTerm m F) ∧
      ∃ d₂ : R, sys.redFinset (@Finset.image _ _ (Classical.decEq R) (hc m) F') c d₂ := by
  classical
  let S : Finset R := S₀.filter (· ≠ 0)
  obtain ⟨d₁, hredS⟩ := sys.red_trans hred₀ fun b hbS₀ hb0 ↦
    ⟨0, sys.redFinset_zero_of_dvd hb0 (Finset.mem_filter.2 ⟨hbS₀, hb0⟩) dvd_rfl⟩
  have hex_Fg : ∀ g : S,
      ∃ F_g : Finset (MvPolynomial σ R),
        (F_g : Set (MvPolynomial σ R)) ⊆ B' ∧
        (∀ b ∈ F_g, b ≠ 0) ∧
        (∀ b ∈ F_g, ht m b ≤ lcmTerm m F) ∧
        ∃ d_g : R, sys.redFinset (F_g.image (hc m)) g.1 d_g := by
    intro g
    have hg0 : g.1 ≠ 0 := (Finset.mem_filter.1 g.2).2
    have hgG : g.1 ∈ oracle.groebner (@Finset.image _ _ (Classical.decEq R) (hc m) F) :=
      Finset.mem_coe.1 (hS₀G (Finset.mem_filter.1 g.2).1)
    obtain ⟨h, hh_eq, hq_star⟩ := hG F hF_sub hF_nz g.1 hgG
    obtain ⟨hqg0, hqg_ht, hqg_hc⟩ := ht_hc_of_sum_cofactor_ne_zero m h hg0 hh_eq
    obtain ⟨F_g, hFgB, hFgnz, hFgle, d_g, hred_g⟩ :=
      exists_redFinset_hc_of_polyRedStar_zero m sys hq_star hqg0
    rw [hqg_ht] at hFgle
    rw [hqg_hc] at hred_g
    exact ⟨F_g, hFgB, hFgnz, hFgle, d_g, hred_g⟩
  choose F_g hFgB hFgnz hFgle d_g hred_g using hex_Fg
  let F' : Finset (MvPolynomial σ R) := S.attach.biUnion F_g
  refine ⟨F', ?_, ?_, ?_, ?_⟩
  · intro b hb
    simp only [F', Finset.coe_biUnion, Finset.mem_coe, Finset.mem_attach,
      Set.mem_iUnion, exists_prop, true_and] at hb
    rcases hb with ⟨g, hbg⟩
    exact hFgB g hbg
  · intro b hb
    simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and] at hb
    rcases hb with ⟨g, hbg⟩
    exact hFgnz g b hbg
  · intro b hb
    simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and] at hb
    rcases hb with ⟨g, hbg⟩
    exact hFgle g b hbg
  · obtain ⟨d₂, hredF'⟩ := sys.red_trans (T := F'.image (hc m)) hredS fun g hgS _ ↦ by
      refine ⟨d_g ⟨g, hgS⟩, sys.redFinset_mono ?_ (hred_g ⟨g, hgS⟩)⟩
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨b, hbFg, rfl⟩
      refine Finset.mem_image_of_mem (hc m) ?_
      simp only [F', Finset.mem_biUnion, Finset.mem_attach, true_and]
      exact ⟨⟨g, hgS⟩, hbFg⟩
    exact ⟨d₂, hredF'⟩

private lemma exists_polyRedSet_of_redFinset_hc {dec : DecidableEq R}
    {B : Set (MvPolynomial σ R)} {F' : Finset (MvPolynomial σ R)}
    (hF'B : (F' : Set (MvPolynomial σ R)) ⊆ B) (hF'nz : ∀ b ∈ F', b ≠ 0)
    {q : MvPolynomial σ R} {t : σ →₀ ℕ} (ht_supp : t ∈ q.support)
    (hF'le : ∀ b ∈ F', ht m b ≤ t) {d₂ : R}
    (hredF' : sys.redFinset (@Finset.image _ _ dec (hc m) F') (q.coeff t) d₂) :
    ∃ q' : MvPolynomial σ R, polyRedSet m sys B q q' := by
  classical
  have hF'ne : F'.Nonempty := by
    obtain ⟨x, hx⟩ := sys.nonempty_of_redFinset hredF'
    rcases Finset.mem_image.1 hx with ⟨b, hbF', _⟩
    exact ⟨b, hbF'⟩
  have hspan' : q.coeff t - d₂ ∈
      Ideal.span ((@Finset.image _ _ dec (hc m) F' : Finset R) : Set R) :=
    sys.sub_mem_span_of_redFinset hredF'
  obtain ⟨k, hsum_k⟩ := exists_coeff_sum_of_mem_span_image_hc m hspan'
  let q' := q - ∑ b : F', monomial (t - ht m b.1) (k b) * b.1
  refine ⟨q', F', hF'B, hF'ne, hF'nz, t, ht_supp, hF'le, d₂, k, ?_, ?_, rfl⟩
  · convert hredF'
  · rw [hsum_k]; ring

/-- Lifting a head-coefficient reduction `q.coeff t → d₂` using `{HC(b) | b ∈ F'}` with
`HT(b) ≤ t` to a one-step polynomial reduction of `q` using `B`. -/
theorem polyRedSet_of_redFinset_hc {dec : DecidableEq R}
    {B : Set (MvPolynomial σ R)} {F' : Finset (MvPolynomial σ R)}
    (hF'B : (F' : Set (MvPolynomial σ R)) ⊆ B) (hF'nz : ∀ b ∈ F', b ≠ 0)
    {q : MvPolynomial σ R} {t : σ →₀ ℕ} (ht_supp : t ∈ q.support)
    (hF'le : ∀ b ∈ F', ht m b ≤ t) {d₂ : R}
    (hredF' : sys.redFinset (@Finset.image _ _ dec (hc m) F') (q.coeff t) d₂) :
    ∃ q' : MvPolynomial σ R, polyRedSet m sys B q q' :=
  exists_polyRedSet_of_redFinset_hc m sys hF'B hF'nz ht_supp hF'le hredF'

private lemma evalRep_top_eq (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)}
    {pDec : ∀ (x : RepItem σ R) (p : F), Decidable (x.poly = p.1)}
    {w : σ →₀ ℕ} (l : List (RepItem σ R))
    (hl : ∀ x ∈ l, x.poly ∈ F ∧ x.exp = w + cofactorTerm m F x.poly) :
    evalRep l = monomial w 1 * ∑ p : F,
      monomial (cofactorTerm m F p.1)
        ((l.filter (fun x ↦ @decide (x.poly = p.1) (pDec x p))).map RepItem.coeff).sum *
          p.1 := by
  classical
  induction l with
  | nil => simp [evalRep]
  | cons x xs ih =>
    rcases hl x (List.mem_cons_self ..) with ⟨hxF, hxexp⟩
    have ih' := ih fun y hy ↦ hl y (List.mem_cons_of_mem x hy)
    simp only [evalRep, List.map_cons, List.sum_cons, List.filter_cons] at ih' ⊢
    have hmon : monomial (w + cofactorTerm m F x.poly) x.coeff * x.poly =
        monomial w 1 * (monomial (cofactorTerm m F x.poly) x.coeff * x.poly) := by
      rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, one_mul]
    rw [ih', hxexp, hmon, ← mul_add]
    congr 1
    have hsplit : monomial (cofactorTerm m F x.poly) x.coeff * x.poly =
        ∑ p : F, if x.poly = p.1 then
          monomial (cofactorTerm m F p.1) x.coeff * p.1 else 0 := by
      have h1 : (∑ p : F, if (⟨x.poly, hxF⟩ : F) = p then
          monomial (cofactorTerm m F p.1) x.coeff * p.1 else 0) =
          monomial (cofactorTerm m F x.poly) x.coeff * x.poly := by simp
      rw [← h1]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      by_cases hxp : x.poly = p.1 <;> simp [hxp, Subtype.ext_iff]
    rw [hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hxp : x.poly = p.1 <;> simp [hxp, add_mul, map_add]

private lemma exists_polyRedSet_of_validRep
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hHead : ∀ (F : Finset (MvPolynomial σ R)),
      (F : Set (MvPolynomial σ R)) ⊆ B → (∀ p ∈ F, p ≠ 0) →
      ∀ c ∈ Ideal.span ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R),
        c ≠ 0 →
        ∃ F' : Finset (MvPolynomial σ R),
          (F' : Set (MvPolynomial σ R)) ⊆ B ∧
          (∀ b ∈ F', b ≠ 0) ∧
          (∀ b ∈ F', ht m b ≤ lcmTerm m F) ∧
          ∃ d₂ : R, sys.redFinset (@Finset.image _ _ (Classical.decEq R) (hc m) F') c d₂)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0)
    {f : MvPolynomial σ R} (hf0 : f ≠ 0) :
    ∀ (D : m.syn) (L : List (RepItem σ R)),
      ValidRep B L → evalRep L = f → repDegree m L ≤ D →
      ∃ f' : MvPolynomial σ R, polyRedSet m sys B f f' := by
  classical
  intro D
  induction D using m.wellFoundedLT_syn.induction with
  | ind D ih =>
    intro L hV hE hD
    have hL_ne : L ≠ [] := fun h0 ↦ by subst h0; simp [evalRep] at hE; exact hf0 hE.symm
    let L_top := L.filter (fun x ↦ m.toSyn (x.exp + ht m x.poly) = D)
    let L_low := L.filter (fun x ↦ m.toSyn (x.exp + ht m x.poly) ≠ D)
    by_cases htop : L_top = []
    · have hlt_all : ∀ x ∈ L, m.toSyn (x.exp + ht m x.poly) < D := fun x hx ↦
        lt_of_le_of_ne ((le_repDegree_of_mem m hx).trans hD) fun heq ↦ by
          have hx_top : x ∈ L_top := List.mem_filter.2 ⟨hx, decide_eq_true heq⟩
          rw [htop] at hx_top; cases hx_top
      exact ih (repDegree m L) (repDegree_lt_of_forall_lt m hL_ne hlt_all) L hV hE le_rfl
    · let t_D : σ →₀ ℕ := m.toSyn.symm D
      have hx_top_eq : ∀ x ∈ L_top, x.exp + ht m x.poly = t_D := fun x hx ↦
        m.toSyn.injective (by simp [t_D, of_decide_eq_true (List.mem_filter.1 hx).2])
      let F : Finset (MvPolynomial σ R) := (L_top.map (fun x ↦ x.poly)).toFinset
      have hF_sub : (F : Set (MvPolynomial σ R)) ⊆ B := fun p hp ↦ by
        simp only [F, Finset.mem_coe, List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩; exact (hV x (List.mem_filter.1 hx).1).2.1
      have hF_nz : ∀ p ∈ F, p ≠ 0 := fun p hp ↦ by
        simp only [F, List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩; exact (hV x (List.mem_filter.1 hx).1).2.2
      have hlcm_le : lcmTerm m F ≤ t_D := Finset.sup_le fun p hp ↦ by
        simp only [F, List.mem_toFinset, List.mem_map] at hp
        rcases hp with ⟨x, hx, rfl⟩; rw [← hx_top_eq x hx]; exact le_add_self
      let w : σ →₀ ℕ := t_D - lcmTerm m F
      have hw_add : w + lcmTerm m F = t_D := tsub_add_cancel_of_le hlcm_le
      have hx_exp : ∀ x ∈ L_top, x.exp = w + cofactorTerm m F x.poly := fun x hx ↦ by
        have hpF : x.poly ∈ F := by
          simp only [F, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩
        exact add_right_cancel (by rw [hx_top_eq x hx, add_assoc, cofactorTerm_add_ht m hpF,
          hw_add])
      let a : F → R := fun p ↦ ((L_top.filter (fun x ↦ x.poly = p.1)).map RepItem.coeff).sum
      have heval_part : evalRep L = evalRep L_top + evalRep L_low := by
        simpa [L_top, L_low] using
          evalRep_filter_partition (fun x ↦ decide (m.toSyn (x.exp + ht m x.poly) = D)) L
      have heval_top :
          evalRep L_top = monomial w 1 * ∑ p : F, monomial (cofactorTerm m F p.1) (a p) * p.1 :=
        evalRep_top_eq m L_top fun x hx ↦
          ⟨by simp only [F, List.mem_toFinset, List.mem_map]; exact ⟨x, hx, rfl⟩, hx_exp x hx⟩
      have hlow_coeff : (evalRep L_low).coeff t_D = 0 := by
        have hlist_low : ∀ l : List (RepItem σ R),
            (∀ x ∈ l, (monomial x.exp x.coeff * x.poly).coeff t_D = 0) →
            (evalRep l).coeff t_D = 0 := by
          intro l hl
          induction l with
          | nil => simp [evalRep]
          | cons x xs ihl =>
            simp only [evalRep, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
              Finsupp.add_apply] at ihl ⊢
            rw [hl x (List.mem_cons_self ..), zero_add,
              ihl (fun y hy ↦ hl y (List.mem_cons_of_mem x hy))]
        refine hlist_low L_low fun x hx ↦ ?_
        apply m.coeff_eq_zero_of_lt
        have hlt : m.toSyn (x.exp + ht m x.poly) < D := lt_of_le_of_ne
          ((le_repDegree_of_mem m (List.mem_filter.1 hx).1).trans hD)
          (of_decide_eq_true (List.mem_filter.1 hx).2)
        simpa [t_D] using lt_of_le_of_lt (degree_monomial_mul_le m x.exp x.coeff x.poly) hlt
      let c : R := ∑ p : F, a p * hc m p.1
      have hf_coeff_tD : f.coeff t_D = c := by
        rw [← hE, heval_part, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hlow_coeff, add_zero,
          heval_top, ← hw_add, MvPolynomial.coeff_monomial_mul, one_mul, coeff_sum_cofactor_eq]
      rcases eq_or_ne c 0 with hc0 | hc0
      · have ha_syz : a ∈ headCoeffSyzygySubmodule m F := hc0
        rw [← hsyz F] at ha_syz
        obtain ⟨μ, hμ⟩ := (Finsupp.mem_span_iff_linearCombination R (syzGen F) a).1 ha_syz
        let S_μ : List (syzGen F) := μ.support.toList
        have hq_decomp :
            (∑ p : F, monomial (cofactorTerm m F p.1) (a p) * p.1) =
              (S_μ.map fun b ↦
                monomial 0 (μ b) *
                  (∑ p : F, monomial (cofactorTerm m F p.1) (b.1 p) * p.1)).sum := by
          have ha_p : ∀ p : F, a p = ∑ b ∈ μ.support, μ b * b.1 p := fun p ↦ by
            rw [← hμ, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
            exact Finset.sum_congr rfl fun b _ ↦ by simp [smul_eq_mul]
          simp_rw [ha_p]
          have hswap :
              (∑ p : F, monomial (cofactorTerm m F p.1) (∑ b ∈ μ.support, μ b * b.1 p) * p.1) =
              ∑ b ∈ μ.support,
                monomial 0 (μ b) * (∑ p : F, monomial (cofactorTerm m F p.1) (b.1 p) * p.1) := by
            have hterm : ∀ p : F,
                monomial (cofactorTerm m F p.1) (∑ b ∈ μ.support, μ b * b.1 p) * p.1 =
                ∑ b ∈ μ.support,
                  monomial 0 (μ b) * (monomial (cofactorTerm m F p.1) (b.1 p) * p.1) := by
              intro p
              rw [map_sum (monomial (cofactorTerm m F p.1)), Finset.sum_mul]
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              symm
              rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, zero_add]
            simp_rw [hterm]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun b _ ↦ by rw [Finset.mul_sum]
          rw [hswap]; simp [S_μ]
        have hex_Lb : ∀ b : syzGen F,
            ∃ L_b' : List (RepItem σ R),
              ValidRep B L_b' ∧
              evalRep L_b' =
                monomial w (μ b) * (∑ p : F, monomial (cofactorTerm m F p.1) (b.1 p) * p.1) ∧
              (L_b' ≠ [] → repDegree m L_b' < D) := by
          intro b
          let q_b := ∑ p : F, monomial (cofactorTerm m F p.1) (b.1 p) * p.1
          by_cases hqb0 : q_b = 0
          · exact ⟨[], (by intro _ h; cases h),
              by simp only [evalRep, List.map_nil, List.sum_nil]
                 exact (mul_eq_zero_of_right _ hqb0).symm,
              fun h ↦ False.elim (h rfl)⟩
          · have hqb_M : IsMPoly m syzGen B q_b := ⟨F, hF_sub, hF_nz, b.1, b.2, rfl⟩
            obtain ⟨L_b, hVb, hEb, hDb⟩ := exists_validRep_of_polyRedStar_zero m sys (hM q_b hqb_M)
            obtain ⟨L_b', hVb', hEb', hDb'⟩ := scale_shift_validRep m (μ b) w hVb
            refine ⟨L_b', hVb', hEb'.trans (hEb ▸ rfl), fun hne' ↦ ?_⟩
            obtain ⟨hne_b, hdeg'⟩ := hDb' hne'
            have hb_syz : b.1 ∈ headCoeffSyzygySubmodule m F :=
              hsyz F ▸ Submodule.subset_span b.2
            have hht_lt : ht m q_b ≺[m] lcmTerm m F :=
              support_lt_lcmTerm_of_syzygy m hb_syz (ht_mem_support m hqb0)
            have hdeg_lt : m.toSyn w + repDegree m L_b < D := by
              have h2 := add_lt_add_right (lt_of_le_of_lt (hDb hne_b) hht_lt) (m.toSyn w)
              rwa [← map_add, hw_add, show m.toSyn t_D = D from m.toSyn.apply_symm_apply D] at h2
            exact lt_of_le_of_lt hdeg' hdeg_lt
        choose L_b' hVb' hEb' hDb' using hex_Lb
        let L_M : List (RepItem σ R) := S_μ.flatMap L_b'
        let L' : List (RepItem σ R) := L_M ++ L_low
        have hV' : ValidRep B L' := fun x hx ↦ by
          rcases List.mem_append.1 hx with hM_mem | hlow_mem
          · simp only [L_M, List.mem_flatMap] at hM_mem
            rcases hM_mem with ⟨b, _, hxb⟩; exact hVb' b _ hxb
          · exact hV x (List.mem_filter.1 hlow_mem).1
        have hE' : evalRep L' = f := by
          have hLM_eval : evalRep L_M = evalRep L_top := by
            rw [evalRep_flatMap, List.map_congr_left (fun b _ ↦ hEb' b), heval_top, hq_decomp,
              ← sum_map_mul_left]
            congr 1
            refine List.map_congr_left fun b _ ↦ ?_
            rw [← mul_assoc, MvPolynomial.monomial_mul_monomial, add_zero, one_mul]
          calc evalRep L' = evalRep L_M + evalRep L_low := by simp [evalRep, L']
            _ = evalRep L_top + evalRep L_low := by rw [hLM_eval]
            _ = f := by rw [← heval_part, hE]
        have hL'_ne : L' ≠ [] :=
          fun h0 ↦ by rw [h0] at hE'; simp [evalRep] at hE'; exact hf0 hE'.symm
        have hD' : repDegree m L' < D := by
          refine repDegree_lt_of_forall_lt m hL'_ne fun x hx ↦ ?_
          rcases List.mem_append.1 hx with hM_mem | hlow_mem
          · simp only [L_M, List.mem_flatMap] at hM_mem
            rcases hM_mem with ⟨b, _, hxb⟩
            exact lt_of_le_of_lt (le_repDegree_of_mem m hxb) (hDb' b (List.ne_nil_of_mem hxb))
          · exact lt_of_le_of_ne ((le_repDegree_of_mem m (List.mem_filter.1 hlow_mem).1).trans hD)
              (of_decide_eq_true (List.mem_filter.1 hlow_mem).2)
        exact ih (repDegree m L') hD' L' hV' hE' le_rfl
      · have htD_supp : t_D ∈ f.support := MvPolynomial.mem_support_iff.2 (hf_coeff_tD ▸ hc0)
        have hc_span : c ∈ Ideal.span
            ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R) :=
          Ideal.sum_mem _ fun p _ ↦ Ideal.mul_mem_left _ (a p)
            (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem (hc m) p.2)))
        obtain ⟨F', hF'B, hF'nz, hF'le_lcm, d₂, hredF'⟩ := hHead F hF_sub hF_nz c hc_span hc0
        have hF'le : ∀ b ∈ F', ht m b ≤ t_D := fun b hb ↦ (hF'le_lcm b hb).trans hlcm_le
        rw [← hf_coeff_tD] at hredF'
        exact exists_polyRedSet_of_redFinset_hc m sys hF'B hF'nz htD_supp hF'le hredF'

/-- Head-coefficient reduction criterion for weak polynomial Gröbner bases: if every nonzero
element of the head-coefficient ideal of any finite `F ⊆ B` reduces in one step using `{HC(b)}`
for some `F' ⊆ B` with `HT(b) ≤ lcmTerm m F`, and every M-polynomial of `B` reduces to `0`, then
`B` is a weak Gröbner basis of `(B)`. -/
theorem weakPolyGroebnerBasis_of_headCoeffRed
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hHead : ∀ (F : Finset (MvPolynomial σ R)),
      (F : Set (MvPolynomial σ R)) ⊆ B → (∀ p ∈ F, p ≠ 0) →
      ∀ c ∈ Ideal.span ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R),
        c ≠ 0 →
        ∃ F' : Finset (MvPolynomial σ R),
          (F' : Set (MvPolynomial σ R)) ⊆ B ∧
          (∀ b ∈ F', b ≠ 0) ∧
          (∀ b ∈ F', ht m b ≤ lcmTerm m F) ∧
          ∃ d₂ : R, sys.redFinset (@Finset.image _ _ (Classical.decEq R) (hc m) F') c d₂)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsWeakPolyGroebnerBasis m sys B (Ideal.span B) := by
  refine ⟨Ideal.subset_span, rfl, ?_⟩
  intro f hf
  induction f using (wellFounded_polyRed m sys).induction with
  | h f ih =>
    rcases eq_or_ne f 0 with rfl | hf0
    · exact .refl
    · obtain ⟨L, hV, hE⟩ := exists_validRep_of_mem_span hf
      obtain ⟨f', hstep⟩ :=
        exists_polyRedSet_of_validRep m sys hsyz hHead hM hf0 (repDegree m L) L hV hE le_rfl
      have hf'_span : f' ∈ Ideal.span B := by
        have hsub : f - f' ∈ Ideal.span B := sub_mem_span_of_polyRedSet m sys hstep
        have heq : f' = f - (f - f') := by ring
        rw [heq]
        exact Ideal.sub_mem _ hf hsub
      exact .head hstep (ih f' ⟨B, hstep⟩ hf'_span)

/-- **Theorem 6.1** (Section 6, line 194, single-representation G-polynomials): if every
G-polynomial (for some choice of head-coefficient representation) and every M-polynomial of `B`
reduces to `0` using `B`, then every polynomial in `(B)` reduces to `0` using `B`, so `B` is a
weak Gröbner basis of `(B)`. -/
theorem weakPolyGroebnerBasis_of_criticalPairs_exists {oracle : WeakGroebnerOracle sys}
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hG : HasGPolyRedStarZero m oracle B B)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsWeakPolyGroebnerBasis m sys B (Ideal.span B) := by
  refine weakPolyGroebnerBasis_of_headCoeffRed m sys hsyz
    (fun F hF_sub hF_nz c hc_span hc0 ↦ ?_) hM
  classical
  let img : Finset R := @Finset.image _ _ (Classical.decEq R) (hc m) F
  change c ∈ Ideal.span (img : Set R) at hc_span
  have hstar_c : sys.RedStar (oracle.groebner img : Set R) c 0 :=
    (oracle.isWeakGroebnerBasis img).2.2 c hc_span
  rcases Relation.ReflTransGen.cases_head hstar_c with h0 | ⟨d₀, ⟨S₀, hS₀G, hred₀⟩, _⟩
  · exact False.elim (hc0 h0)
  · exact exists_redFinset_hc_of_redFinset_groebner m sys hG hF_sub hF_nz hS₀G hred₀

/-- **Theorem 6.1** (Section 6, line 194): if every G-polynomial and M-polynomial of `B`
reduces to `0` using `B`, then every polynomial in `(B)` reduces to `0` using `B`, so `B` is
a weak Gröbner basis of `(B)`. -/
theorem weakPolyGroebnerBasis_of_criticalPairs {oracle : WeakGroebnerOracle sys}
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hG : ∀ q : MvPolynomial σ R, IsGPoly m oracle B q → PolyRedStar m sys B q 0)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsWeakPolyGroebnerBasis m sys B (Ideal.span B) :=
  weakPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz
    (hasGPolyRedStarZero_of_forall_isGPoly m hG) hM

/-- If a nonzero polynomial `u` reduces to `0` using `B`, then its head coefficient `HC(u)` lies
in the ideal generated by `{HC(b) | b ∈ F_u}` for some finite subset `F_u ⊆ B` of nonzero
polynomials with `HT(b) ≤ HT(u)`. -/
lemma exists_finset_hc_span_of_polyRedStar_zero
    {B : Set (MvPolynomial σ R)}
    {u : MvPolynomial σ R} (hu0 : PolyRedStar m sys B u 0) (hune : u ≠ 0) :
    ∃ F_u : Finset (MvPolynomial σ R),
      (F_u : Set (MvPolynomial σ R)) ⊆ B ∧
      (∀ b ∈ F_u, b ≠ 0) ∧
      (∀ b ∈ F_u, ht m b ≤ ht m u) ∧
      hc m u ∈ Ideal.span
        ((@Finset.image _ _ (Classical.decEq R) (hc m) F_u : Finset R) : Set R) := by
  classical
  induction hu0 using Relation.ReflTransGen.head_induction_on with
  | refl => exact False.elim (hune rfl)
  | @head u₁ u₂ hstep₁ hrest₁ ih₁ =>
    obtain ⟨F₁, hF₁B, _, hF₁nz, w₁, hw₁supp, hF₁le, d₁', k₁, hred₁, hc_eq₁, hu₂_eq⟩ := hstep₁
    by_cases hw₁_ht : w₁ = ht m u₁
    · subst hw₁_ht
      have hsub1 : hc m u₁ - d₁' ∈ Ideal.span ((F₁.image (hc m) : Finset R) : Set R) := by
        rw [← coeff_ht m]; exact sys.sub_mem_span_of_redFinset hred₁
      have hu₂_coeff : u₂.coeff (ht m u₁) = d₁' :=
        coeff_eq_of_polyRedFinset_at m hF₁le hc_eq₁ hu₂_eq
      rcases eq_or_ne u₂ 0 with rfl | hu₂_ne
      · simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hu₂_coeff
        subst hu₂_coeff; rw [sub_zero] at hsub1; exact ⟨F₁, hF₁B, hF₁nz, hF₁le, hsub1⟩
      · by_cases hd10 : d₁' = 0
        · subst hd10; rw [sub_zero] at hsub1; exact ⟨F₁, hF₁B, hF₁nz, hF₁le, hsub1⟩
        · have hu₂_ht_eq : ht m u₂ = ht m u₁ := m.toSyn.injective <| le_antisymm
            (polyRedFinset_sub_ht_le m hF₁le hu₂_eq le_rfl hu₂_ne)
            (le_ht m (MvPolynomial.mem_support_iff.2 (hu₂_coeff ▸ hd10)))
          have hu₂_hc : hc m u₂ = d₁' := by rw [← coeff_ht m, hu₂_ht_eq, hu₂_coeff]
          obtain ⟨F₂, hF₂B, hF₂nz, hF₂le, hmem2⟩ := ih₁ hu₂_ne
          rw [hu₂_ht_eq] at hF₂le; rw [hu₂_hc] at hmem2
          refine ⟨F₁ ∪ F₂, by rw [Finset.coe_union]; exact Set.union_subset hF₁B hF₂B, ?_, ?_, ?_⟩
          · intro b hb
            exact (Finset.mem_union.1 hb).elim (hF₁nz b) (hF₂nz b)
          · intro b hb
            exact (Finset.mem_union.1 hb).elim (hF₁le b) (hF₂le b)
          · have hmono1 : Ideal.span ((F₁.image (hc m) : Finset R) : Set R) ≤
                Ideal.span (((F₁ ∪ F₂).image (hc m) : Finset R) : Set R) :=
              Ideal.span_mono
                (Finset.coe_subset.2 (Finset.image_subset_image Finset.subset_union_left))
            have hmono2 : Ideal.span ((F₂.image (hc m) : Finset R) : Set R) ≤
                Ideal.span (((F₁ ∪ F₂).image (hc m) : Finset R) : Set R) :=
              Ideal.span_mono
                (Finset.coe_subset.2 (Finset.image_subset_image Finset.subset_union_right))
            rw [show hc m u₁ = (hc m u₁ - d₁') + d₁' by ring]
            exact Ideal.add_mem _ (hmono1 hsub1) (hmono2 hmem2)
    · obtain ⟨hu₂_ne, hu₂_ht, hu₂_hc⟩ :=
        polyRedFinset_ht_hc_eq_of_ne m hune hw₁supp hw₁_ht hF₁le hu₂_eq
      obtain ⟨F₂, hF₂B, hF₂nz, hF₂le, hmem2⟩ := ih₁ hu₂_ne
      rw [hu₂_ht] at hF₂le; rw [hu₂_hc] at hmem2
      exact ⟨F₂, hF₂B, hF₂nz, hF₂le, hmem2⟩

/-- Lifting a weak polynomial Gröbner basis to a strong one when each finite subset `F ⊆ B` of
nonzero polynomials admits a strong Gröbner basis `G` of `(HC(F))` modulo which `q.coeff t` is in
normal form whenever `q` is in normal form wrt `B` and `lcmTerm m F ≤ t`. -/
theorem strongPolyGroebnerBasis_of_headCoeffStrong {B : Set (MvPolynomial σ R)}
    (hweak : IsWeakPolyGroebnerBasis m sys B (Ideal.span B))
    (hStrong : ∀ F : Finset (MvPolynomial σ R),
      (F : Set (MvPolynomial σ R)) ⊆ B → (∀ p ∈ F, p ≠ 0) →
      ∃ G : Set R,
        sys.IsStrongGroebnerBasis G
          (Ideal.span ((@Finset.image _ _ (Classical.decEq R) (hc m) F : Finset R) : Set R)) ∧
        ∀ q : MvPolynomial σ R, IsPolyNormalForm m sys B q →
          ∀ t : σ →₀ ℕ, lcmTerm m F ≤ t → sys.IsNormalForm G (q.coeff t)) :
    IsStrongPolyGroebnerBasis m sys B (Ideal.span B) := by
  classical
  have hcoset : ∀ p₁ p₂ : MvPolynomial σ R, p₁ - p₂ ∈ Ideal.span B →
      ∀ q₁ q₂ : MvPolynomial σ R,
        PolyRedStar m sys B p₁ q₁ → IsPolyNormalForm m sys B q₁ →
        PolyRedStar m sys B p₂ q₂ → IsPolyNormalForm m sys B q₂ → q₁ = q₂ := by
    intro p₁ p₂ hp12 q₁ q₂ hpq₁ hq₁nf hpq₂ hq₂nf
    by_contra hne
    have hq12 : q₁ - q₂ ∈ Ideal.span B := by
      have hp1q1 : p₁ - q₁ ∈ Ideal.span B := sub_mem_span_of_polyRedStar m sys hpq₁
      have hp2q2 : p₂ - q₂ ∈ Ideal.span B := sub_mem_span_of_polyRedStar m sys hpq₂
      have heq : q₁ - q₂ = (p₁ - p₂) - (p₁ - q₁) + (p₂ - q₂) := by ring
      rw [heq]
      exact Ideal.add_mem _ (Ideal.sub_mem _ hp12 hp1q1) hp2q2
    let h : MvPolynomial σ R := q₁ - q₂
    have hh0 : h ≠ 0 := sub_ne_zero.2 hne
    let t : σ →₀ ℕ := ht m h
    have hhc0 : hc m h ≠ 0 := (hc_ne_zero_iff m).2 hh0
    have hcoeff_h : h.coeff t = q₁.coeff t - q₂.coeff t := by
      change (q₁ - q₂).coeff t = q₁.coeff t - q₂.coeff t
      rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    obtain ⟨F_t, hFtB, hFtnz, hFtle, hhc_span⟩ :=
      exists_finset_hc_span_of_polyRedStar_zero m sys (hweak.2.2 h hq12) hh0
    have hlcm_Ft : lcmTerm m F_t ≤ t := Finset.sup_le hFtle
    have hdiff_span : q₁.coeff t - q₂.coeff t ∈
        Ideal.span ((@Finset.image _ _ (Classical.decEq R) (hc m) F_t : Finset R) : Set R) := by
      rw [← hcoeff_h, coeff_ht]
      exact hhc_span
    obtain ⟨G_t, hstrong_t, hnf_G⟩ := hStrong F_t hFtB hFtnz
    have heq_coeff : q₁.coeff t = q₂.coeff t :=
      hstrong_t.2.2.2.2 (q₁.coeff t) (q₂.coeff t) hdiff_span
        (q₁.coeff t) (q₂.coeff t) .refl (hnf_G q₁ hq₁nf t hlcm_Ft)
        .refl (hnf_G q₂ hq₂nf t hlcm_Ft)
    apply hhc0
    rw [← coeff_ht m, hcoeff_h, heq_coeff, sub_self]
  refine ⟨hweak.1, hweak.2.1, hweak.2.2, ?_, hcoset⟩
  intro p
  obtain ⟨q, hpq, hqnf⟩ := exists_polyRedStar_isPolyNormalForm m sys B p
  exact ⟨q, ⟨hpq, hqnf⟩, fun q' ⟨hpq', hq'nf⟩ ↦ hcoset p p (by simp) q' q hpq' hq'nf hpq hqnf⟩

/-- **Theorem 6.2** (Section 6, line 197, single-representation G-polynomials): under the
single-representation hypotheses of Theorem 6.1, if `Gröbner` gives strong Gröbner bases on `R`,
then `B` is a strong Gröbner basis of `(B)`. -/
theorem strongPolyGroebnerBasis_of_criticalPairs_exists {oracle : StrongGroebnerOracle sys}
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hG : HasGPolyRedStarZero m oracle.toWeakGroebnerOracle B B)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsStrongPolyGroebnerBasis m sys B (Ideal.span B) := by
  classical
  refine strongPolyGroebnerBasis_of_headCoeffStrong m sys
    (weakPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz hG hM) fun F hFB hFnz ↦ ?_
  let img : Finset R := @Finset.image _ _ (Classical.decEq R) (hc m) F
  refine ⟨(oracle.groebner img : Set R), oracle.isStrongGroebnerBasis img,
    fun q hqnf t hlcm d ⟨S₀, hS₀G, hred₀⟩ ↦ ?_⟩
  have hqt0 : q.coeff t ≠ 0 := fun h0 ↦ sys.not_redFinset_zero S₀ d (h0 ▸ hred₀)
  have hqt_supp : t ∈ q.support := MvPolynomial.mem_support_iff.2 hqt0
  obtain ⟨F', hF'B, hF'nz, hF'le_lcm, d₂, hredF'⟩ :=
    exists_redFinset_hc_of_redFinset_groebner m sys hG hFB hFnz hS₀G hred₀
  have hF'le : ∀ b ∈ F', ht m b ≤ t := fun b hb ↦ (hF'le_lcm b hb).trans hlcm
  obtain ⟨q', hstep⟩ := exists_polyRedSet_of_redFinset_hc m sys hF'B hF'nz hqt_supp hF'le hredF'
  exact hqnf q' hstep

/-- **Theorem 6.2** (Section 6, line 197): under the hypotheses of Theorem 6.1, if `Gröbner`
gives strong Gröbner bases on `R`, then `B` is a strong Gröbner basis of `(B)`. -/
theorem strongPolyGroebnerBasis_of_criticalPairs {oracle : StrongGroebnerOracle sys}
    {syzGen : ∀ F : Finset (MvPolynomial σ R), Set (F → R)}
    (hsyz : ∀ F : Finset (MvPolynomial σ R),
      Submodule.span R (syzGen F) = headCoeffSyzygySubmodule m F)
    {B : Set (MvPolynomial σ R)}
    (hG : ∀ q : MvPolynomial σ R, IsGPoly m oracle.toWeakGroebnerOracle B q →
      PolyRedStar m sys B q 0)
    (hM : ∀ q : MvPolynomial σ R, IsMPoly m syzGen B q → PolyRedStar m sys B q 0) :
    IsStrongPolyGroebnerBasis m sys B (Ideal.span B) :=
  strongPolyGroebnerBasis_of_criticalPairs_exists m sys hsyz
    (hasGPolyRedStarZero_of_forall_isGPoly m hG) hM

end CriticalPairTheorems

end Papers.arxiv_2306_09602
