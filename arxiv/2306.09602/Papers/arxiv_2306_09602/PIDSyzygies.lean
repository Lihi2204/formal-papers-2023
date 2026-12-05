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

public import Papers.arxiv_2306_09602.CriticalPairs

/-!
# Pairwise Syzygies and GCD Bases over Principal Ideal Domains

Formalizes the pairwise syzygy generation and singleton GCD weak Gröbner oracle over Principal
Ideal Domains from Section 7 ("Instances of the Algorithm over Various Structures") of Kapur and
Narendran (`arXiv:2306.09602`):

- `pairSyzygySubmodule`, `pid_pair_syzygy_span`, `indexedSyzygySubmodule`,
  `indexedPairSyzVec`, `indexedPairSyzGen`, and `pid_finite_syzygy_span_pairwise`: literal
  2-element and indexed finite-family pairwise syzygy generation over a PID $R$.
- `pairSyzVec`, `pairSyzGen`, and `span_pairSyzGen_eq_headCoeffSyzygySubmodule`: over any PID $R$,
  the pairwise syzygies $\langle \mathrm{lcm}(c_p, c_q)/c_p, -\mathrm{lcm}(c_p, c_q)/c_q \rangle$
  span the full head-coefficient syzygy module `headCoeffSyzygySubmodule m F`.
- `pid_singleton_gcd_weakGroebnerBasis` and `pidGcdOracle`: over any PID $R$, the gcd of a
  finite subset generates the same ideal and forms a weak Gröbner basis.

## Main declarations

- `Papers.arxiv_2306_09602.pairSyzygySubmodule`,
  `Papers.arxiv_2306_09602.pid_pair_syzygy_span`,
  `Papers.arxiv_2306_09602.indexedSyzygySubmodule`,
  `Papers.arxiv_2306_09602.indexedPairSyzVec`,
  `Papers.arxiv_2306_09602.indexedPairSyzGen`,
  `Papers.arxiv_2306_09602.pid_finite_syzygy_span_pairwise`: ring-level pairwise syzygy span.
- `Papers.arxiv_2306_09602.pairSyzVec`, `Papers.arxiv_2306_09602.pairSyzGen`: pairwise syzygies.
- `Papers.arxiv_2306_09602.span_pairSyzGen_eq_headCoeffSyzygySubmodule`: pairwise syzygy span.
- `Papers.arxiv_2306_09602.pid_singleton_gcd_weakGroebnerBasis`,
  `Papers.arxiv_2306_09602.pidGcdOracle`: weak Gröbner oracle on a PID via `Finset.gcd`.

## Source correspondence

Corresponds to Section 7 of `main.tex` (lines 206–208).
-/

@[expose] public section

namespace Papers.arxiv_2306_09602

open MvPolynomial
open scoped MonomialOrder

section PIDPairwiseSyzygies

/-- The `R`-submodule `{v : Fin 2 → R | v 0 * a + v 1 * b = 0}` of 2-element syzygies of
`a, b : R` (Section 7, line 208). -/
def pairSyzygySubmodule {R : Type*} [CommRing R] (a b : R) : Submodule R (Fin 2 → R) where
  carrier := {v : Fin 2 → R | v 0 * a + v 1 * b = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hu hv ⊢
    rw [add_mul, add_mul, add_add_add_comm, hu, hv, add_zero]
  smul_mem' r {v} hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hv ⊢
    rw [mul_assoc, mul_assoc, ← mul_add, hv, mul_zero]

/-- Unfolding lemma for `pairSyzygySubmodule`. -/
lemma pairSyzygySubmodule_def {R : Type*} [CommRing R] (a b : R) :
    (pairSyzygySubmodule a b : Set (Fin 2 → R)) = {v : Fin 2 → R | v 0 * a + v 1 * b = 0} := rfl

/-- Membership characterization of `pairSyzygySubmodule`. -/
@[simp, grind =]
lemma mem_pairSyzygySubmodule_iff {R : Type*} [CommRing R] {a b : R} {v : Fin 2 → R} :
    v ∈ pairSyzygySubmodule a b ↔ v 0 * a + v 1 * b = 0 := Iff.rfl

/-- The `R`-submodule `{v : ι → R | ∑ i, v i * c i = 0}` of linear syzygies of an indexed
family `c : ι → R` (Section 6.1, line 187, and Section 7, lines 207–208). -/
def indexedSyzygySubmodule {R ι : Type*} [CommRing R] [Fintype ι] (c : ι → R) :
    Submodule R (ι → R) where
  carrier := {v : ι → R | ∑ i, v i * c i = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hu hv ⊢
    rw [hu, hv, add_zero]
  smul_mem' r {v} hv := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum] at hv ⊢
    rw [hv, mul_zero]

/-- Unfolding lemma for `indexedSyzygySubmodule`. -/
lemma indexedSyzygySubmodule_def {R ι : Type*} [CommRing R] [Fintype ι] (c : ι → R) :
    (indexedSyzygySubmodule c : Set (ι → R)) = {v : ι → R | ∑ i, v i * c i = 0} := rfl

/-- Membership characterization of `indexedSyzygySubmodule`. -/
@[simp, grind =]
lemma mem_indexedSyzygySubmodule_iff {R ι : Type*} [CommRing R] [Fintype ι] {c : ι → R}
    {v : ι → R} : v ∈ indexedSyzygySubmodule c ↔ ∑ i, v i * c i = 0 := Iff.rfl

/-- Pairwise syzygy vector `⟨lcm(c i, c j)/c i, -lcm(c i, c j)/c j⟩` supported on `{i, j}`
for distinct `i, j : ι` in an indexed family `c : ι → R` (Section 7, lines 207–208). -/
noncomputable def indexedPairSyzVec {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    (c : ι → R) (i j : ι) : ι → R :=
  fun r ↦
    if i = j then 0
    else if r = i then Classical.choose (dvd_lcm_left (c i) (c j))
    else if r = j then -(Classical.choose (dvd_lcm_right (c i) (c j)))
    else 0

/-- Unfolding lemma for `indexedPairSyzVec`. -/
lemma indexedPairSyzVec_def {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    (c : ι → R) (i j : ι) :
    indexedPairSyzVec c i j = fun r ↦
      if i = j then 0
      else if r = i then Classical.choose (dvd_lcm_left (c i) (c j))
      else if r = j then -(Classical.choose (dvd_lcm_right (c i) (c j)))
      else 0 := rfl

/-- Pointwise evaluation of `indexedPairSyzVec`. -/
@[simp]
lemma indexedPairSyzVec_apply {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    (c : ι → R) (i j r : ι) :
    indexedPairSyzVec c i j r =
      if i = j then 0
      else if r = i then Classical.choose (dvd_lcm_left (c i) (c j))
      else if r = j then -(Classical.choose (dvd_lcm_right (c i) (c j)))
      else 0 := rfl

/-- Every pairwise syzygy vector `indexedPairSyzVec c i j` lies in `indexedSyzygySubmodule c`. -/
lemma indexedPairSyzVec_mem_indexedSyzygySubmodule {R ι : Type*} [CommRing R] [GCDMonoid R]
    [Fintype ι] [DecidableEq ι] (c : ι → R) (i j : ι) :
    indexedPairSyzVec c i j ∈ indexedSyzygySubmodule c := by
  rw [mem_indexedSyzygySubmodule_iff]
  by_cases hij : i = j
  · subst hij; simp
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hij, Finset.mem_univ j⟩),
      Finset.sum_eq_zero (fun r hr ↦ by
        simp [(Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1, (Finset.mem_erase.1 hr).1]),
      add_zero]
    simp only [indexedPairSyzVec_apply, hij, ↓reduceIte, Ne.symm hij, neg_mul]
    rw [mul_comm _ (c i), ← Classical.choose_spec (dvd_lcm_left (c i) (c j)),
      mul_comm _ (c j), ← Classical.choose_spec (dvd_lcm_right (c i) (c j)), add_neg_cancel]

/-- The set of all pairwise syzygy vectors supported on `{i, j}` (`i ≠ j`) for an indexed
family `c : ι → R` (Section 7, lines 207–208). -/
def indexedPairSyzGen {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    (c : ι → R) : Set (ι → R) :=
  {v : ι → R | ∃ i j : ι, i ≠ j ∧ v = indexedPairSyzVec c i j}

/-- Unfolding lemma for `indexedPairSyzGen`. -/
lemma indexedPairSyzGen_def {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    (c : ι → R) :
    indexedPairSyzGen c = {v : ι → R | ∃ i j : ι, i ≠ j ∧ v = indexedPairSyzVec c i j} := rfl

/-- Membership characterization of `indexedPairSyzGen`. -/
@[simp, grind =]
lemma mem_indexedPairSyzGen_iff {R ι : Type*} [CommRing R] [GCDMonoid R] [DecidableEq ι]
    {c : ι → R} {v : ι → R} :
    v ∈ indexedPairSyzGen c ↔ ∃ i j : ι, i ≠ j ∧ v = indexedPairSyzVec c i j := Iff.rfl

variable {σ R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [GCDMonoid R]

/-- Pairwise syzygy vector `⟨lcm(c_p, c_q)/c_p, -lcm(c_p, c_q)/c_q⟩` supported on `{p, q}`
for distinct `p, q : F` (Section 7, line 208). -/
noncomputable def pairSyzVec (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R))
    (p q : F) : F → R := by
  classical
  exact fun r ↦
    if p = q then 0
    else if r = p then Classical.choose (dvd_lcm_left (hc m p.1) (hc m q.1))
    else if r = q then -(Classical.choose (dvd_lcm_right (hc m p.1) (hc m q.1)))
    else 0

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma mul_pairSyzVec_left (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)}
    {p q : F} (hpq : p ≠ q) :
    hc m p.1 * pairSyzVec m F p q p = GCDMonoid.lcm (hc m p.1) (hc m q.1) := by
  classical
  simp only [pairSyzVec, hpq, ↓reduceIte]
  exact (Classical.choose_spec (dvd_lcm_left (hc m p.1) (hc m q.1))).symm

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma mul_pairSyzVec_right (m : MonomialOrder σ) {F : Finset (MvPolynomial σ R)}
    {p q : F} (hpq : p ≠ q) :
    hc m q.1 * pairSyzVec m F p q q = -(GCDMonoid.lcm (hc m p.1) (hc m q.1)) := by
  classical
  simp only [pairSyzVec, hpq, ↓reduceIte, Ne.symm hpq, mul_neg, neg_inj]
  exact (Classical.choose_spec (dvd_lcm_right (hc m p.1) (hc m q.1))).symm

omit [IsDomain R] [IsPrincipalIdealRing R] in
lemma pairSyzVec_mem_headCoeffSyzygySubmodule (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ R)} {p q : F} :
    pairSyzVec m F p q ∈ headCoeffSyzygySubmodule m F := by
  classical
  change ∑ r : F, pairSyzVec m F p q r * hc m r.1 = 0
  by_cases hpq : p = q
  · subst hpq; simp [pairSyzVec]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hpq, Finset.mem_univ q⟩),
      Finset.sum_eq_zero (fun r hr ↦ by simp [pairSyzVec, hpq,
        (Finset.mem_erase.1 (Finset.mem_erase.1 hr).2).1, (Finset.mem_erase.1 hr).1]),
      add_zero, mul_comm (pairSyzVec m F p q p), mul_pairSyzVec_left m hpq,
      mul_comm (pairSyzVec m F p q q), mul_pairSyzVec_right m hpq, add_neg_cancel]

/-- The set of all pairwise syzygy vectors of `F` (Section 7, lines 207–208). -/
def pairSyzGen (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R)) : Set (F → R) :=
  {v : F → R | ∃ (p q : F), p ≠ q ∧ v = pairSyzVec m F p q}

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma pairSyzGen_subset_syzygy (m : MonomialOrder σ) (F : Finset (MvPolynomial σ R)) :
    pairSyzGen m F ⊆ (headCoeffSyzygySubmodule m F : Set (F → R)) :=
  fun _ ⟨_, _, _, h⟩ ↦ h ▸ pairSyzVec_mem_headCoeffSyzygySubmodule m

private lemma exists_pairSyz_lcm_coeff [DecidableEq R] (m : MonomialOrder σ)
    {F : Finset (MvPolynomial σ R)}
    (hF : ∀ p ∈ F, p ≠ 0) {p₀ : F} {S : Finset F} (hS : S.Nonempty) (hp₀S : ∀ q ∈ S, q ≠ p₀) :
    ∃ (g : R) (w : F → R),
      Ideal.span {g} = Ideal.span (S.image (fun q : F ↦ hc m q.1) : Set R) ∧
      w ∈ Submodule.span R (pairSyzGen m F) ∧
      hc m p₀.1 * w p₀ = GCDMonoid.lcm (hc m p₀.1) g := by
  have hc₀0 : hc m p₀.1 ≠ 0 := (hc_ne_zero_iff m).2 (hF p₀.1 p₀.2)
  induction hS using Finset.Nonempty.cons_induction with
  | singleton q =>
    exact ⟨hc m q.1, pairSyzVec m F p₀ q, by simp,
      Submodule.subset_span ⟨p₀, q, (hp₀S q (Finset.mem_singleton_self q)).symm, rfl⟩,
      mul_pairSyzVec_left m (hp₀S q (Finset.mem_singleton_self q)).symm⟩
  | cons q s hqs _ ih =>
    obtain ⟨g₁, w₁, hg₁_span, hw₁_mem, hw₁_p₀⟩ := ih fun r hr ↦ hp₀S r (Finset.mem_cons_of_mem hr)
    let g₂ := Submodule.IsPrincipal.generator (Ideal.span ({g₁, hc m q.1} : Set R))
    have hg₂_pair : Ideal.span {g₂} = Ideal.span ({g₁, hc m q.1} : Set R) :=
      Ideal.span_singleton_generator _
    have hg₂_span : Ideal.span {g₂} = Ideal.span ((Finset.cons q s hqs).image
        (fun r : F ↦ hc m r.1) : Set R) := by
      rw [hg₂_pair, show ({g₁, hc m q.1} : Set R) = {g₁} ∪ {hc m q.1} by ext; simp [or_comm],
        Ideal.span_union, hg₁_span, ← Ideal.span_union]
      congr 1; ext; simp
    have hg₂_g₁ : g₂ ∣ g₁ := Ideal.mem_span_singleton.1 (hg₂_pair ▸ Ideal.subset_span (by simp))
    have hg₂_cq : g₂ ∣ hc m q.1 :=
      Ideal.mem_span_singleton.1 (hg₂_pair ▸ Ideal.subset_span (by simp))
    have hg₂_ne : g₂ ≠ 0 :=
      fun h ↦ (hc_ne_zero_iff m).2 (hF q.1 q.2) (zero_dvd_iff.1 (h ▸ hg₂_cq))
    obtain ⟨k₁, hk₁⟩ := dvd_lcm_left (hc m p₀.1) g₁
    obtain ⟨kq, hkq⟩ := dvd_lcm_left (hc m p₀.1) (hc m q.1)
    obtain ⟨k₂, hk₂⟩ := dvd_lcm_left (hc m p₀.1) g₂; obtain ⟨m₂, hm₂⟩ :=
      dvd_lcm_right (hc m p₀.1) g₂
    let d := Submodule.IsPrincipal.generator (Ideal.span ({k₁, kq} : Set R))
    have hd_span : Ideal.span {d} = Ideal.span ({k₁, kq} : Set R) :=
      Ideal.span_singleton_generator _
    obtain ⟨u₁, hu₁⟩ := hg₂_g₁; obtain ⟨u₂, hu₂⟩ := hg₂_cq
    obtain ⟨r, s', hrs⟩ :=
      Ideal.mem_span_pair.1 (hg₂_pair ▸ Ideal.subset_span (Set.mem_singleton g₂))
    have hcoprime : r * u₁ + s' * u₂ = 1 := mul_left_cancel₀ hg₂_ne <| by
      calc g₂ * (r * u₁ + s' * u₂) = r * (g₂ * u₁) + s' * (g₂ * u₂) := by ring
        _ = r * g₁ + s' * hc m q.1 := by rw [← hu₁, ← hu₂]
        _ = g₂ * 1 := by rw [hrs, mul_one]
    have hmul_dvd : ∀ {x u : R}, g₂ * u = x →
        GCDMonoid.lcm (hc m p₀.1) x ∣ hc m p₀.1 * (k₂ * u) := fun {x u} hgu ↦
      lcm_dvd ⟨k₂ * u, rfl⟩ ⟨m₂, by rw [← hgu, ← mul_assoc, ← hk₂, hm₂]; ring⟩
    have hd_k₂ : d ∣ k₂ := by
      have hsub : ∀ {x}, x ∈ ({k₁, kq} : Set R) → d ∣ x :=
        fun hx ↦ Ideal.mem_span_singleton.1 (hd_span ▸ Ideal.subset_span hx)
      rw [show k₂ = r * (k₂ * u₁) + s' * (k₂ * u₂) by
        rw [← mul_left_comm k₂ r u₁, ← mul_left_comm k₂ s' u₂, ← mul_add, hcoprime, mul_one]]
      exact dvd_add (dvd_mul_of_dvd_right ((hsub (.inl rfl)).trans
          ((mul_dvd_mul_iff_left hc₀0).1 (hk₁ ▸ hmul_dvd hu₁.symm))) r)
        (dvd_mul_of_dvd_right ((hsub (.inr rfl)).trans
          ((mul_dvd_mul_iff_left hc₀0).1 (hkq ▸ hmul_dvd hu₂.symm))) s')
    obtain ⟨α, β, hαβ⟩ := Ideal.mem_span_pair.1 (hd_span ▸ Ideal.mem_span_singleton.2 hd_k₂)
    refine ⟨g₂, α • w₁ + β • pairSyzVec m F p₀ q, hg₂_span, Submodule.add_mem _
      (Submodule.smul_mem _ α hw₁_mem) (Submodule.smul_mem _ β
        (Submodule.subset_span ⟨p₀, q, (hp₀S q (Finset.mem_cons_self q s)).symm, rfl⟩)), ?_⟩
    have hpair_eq : pairSyzVec m F p₀ q p₀ = kq := mul_left_cancel₀ hc₀0
      (by rw [mul_pairSyzVec_left m (hp₀S q (Finset.mem_cons_self q s)).symm, hkq])
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_left_cancel₀ hc₀0 (by rw [hw₁_p₀, hk₁] : hc m p₀.1 * w₁ p₀ = hc m p₀.1 * k₁),
      hpair_eq, hαβ, ← hk₂]

/-- Over a PID `R`, the pairwise syzygy vectors `pairSyzVec m F p q` span the entire
head-coefficient syzygy module `headCoeffSyzygySubmodule m F` (Section 7, lines 207–208). -/
theorem span_pairSyzGen_eq_headCoeffSyzygySubmodule (m : MonomialOrder σ)
    (F : Finset (MvPolynomial σ R)) (hF : ∀ p ∈ F, p ≠ 0) :
    Submodule.span R (pairSyzGen m F) = headCoeffSyzygySubmodule m F := by
  classical
  refine le_antisymm (Submodule.span_le.2 (pairSyzGen_subset_syzygy m F)) ?_
  induction hn : F.card generalizing F with
  | zero => exact fun a _ ↦ (show a = 0 from funext fun p ↦
      False.elim (by simpa [Finset.card_eq_zero.1 hn] using p.2)) ▸ Submodule.zero_mem _
  | succ n ih =>
    obtain ⟨p₀, hp₀F⟩ := Finset.card_pos.1 (by omega : 0 < F.card)
    let F' := F.erase p₀
    have hF'card : F'.card = n := by rw [Finset.card_erase_of_mem hp₀F, hn]; simp
    have hF'nz : ∀ p ∈ F', p ≠ 0 := fun p hp ↦ hF p (Finset.mem_of_mem_erase hp)
    intro a ha; by_cases hF'empty : F' = ∅
    · have hunique : ∀ p ∈ F, p = p₀ := fun p hp ↦ by
        by_contra h; exact Finset.notMem_empty p (hF'empty ▸ Finset.mem_erase.2 ⟨h, hp⟩)
      have hap₀ : a ⟨p₀, hp₀F⟩ = 0 := (mul_eq_zero.1 <| by
        have ha' : ∑ p : F, a p * hc m p.1 = 0 := ha
        rwa [Finset.sum_eq_single ⟨p₀, hp₀F⟩ (fun p _ hp ↦ hp.elim (Subtype.ext (hunique p.1 p.2)))
          (by simp)] at ha').resolve_right ((hc_ne_zero_iff m).2 (hF p₀ hp₀F))
      exact (show a = 0 from funext fun p ↦
        (Subtype.ext (hunique p.1 p.2) : p = ⟨p₀, hp₀F⟩) ▸ hap₀) ▸ Submodule.zero_mem _
    · have hSne : (Finset.univ.erase ⟨p₀, hp₀F⟩ : Finset F).Nonempty := by
        obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 hF'empty
        exact ⟨⟨q, Finset.mem_of_mem_erase hq⟩, Finset.mem_erase.2
          ⟨fun h ↦ (Finset.mem_erase.1 hq).1 (congrArg Subtype.val h), Finset.mem_univ _⟩⟩
      obtain ⟨g, w, hg_span, hw_mem, hw_p₀⟩ :=
        exists_pairSyz_lcm_coeff m hF (p₀ := ⟨p₀, hp₀F⟩) hSne fun q hq ↦ (Finset.mem_erase.1 hq).1
      have hprod_mem : a ⟨p₀, hp₀F⟩ * hc m p₀ ∈ Ideal.span {g} := by
        rw [hg_span]; have ha' : ∑ p : F, a p * hc m p.1 = 0 := ha
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨p₀, hp₀F⟩), add_eq_zero_iff_eq_neg] at ha'
        rw [ha']; exact Submodule.neg_mem _ (Ideal.sum_mem _ fun q hq ↦ Ideal.mul_mem_left _ (a q)
          (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq))))
      obtain ⟨k₀, hk₀⟩ := dvd_lcm_left (hc m p₀) g
      have hc₀0 : hc m p₀ ≠ 0 := (hc_ne_zero_iff m).2 (hF p₀ hp₀F)
      obtain ⟨c, hc_eq⟩ : k₀ ∣ a ⟨p₀, hp₀F⟩ := (mul_dvd_mul_iff_right hc₀0).1 <| by
        rw [mul_comm k₀, ← hk₀]
        exact lcm_dvd (dvd_mul_left _ _) (Ideal.mem_span_singleton.1 hprod_mem)
      let a' : F → R := a - c • w
      have ha'_p₀ : a' ⟨p₀, hp₀F⟩ = 0 := by
        have hw_p₀_eq : w ⟨p₀, hp₀F⟩ = k₀ := mul_left_cancel₀ hc₀0 (by rw [hw_p₀, hk₀])
        simp only [a', Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hw_p₀_eq, hc_eq]; ring
      let u : F' → R := fun q ↦ a' ⟨q.1, Finset.mem_of_mem_erase q.2⟩
      have hu_syz : u ∈ headCoeffSyzygySubmodule m F' := by
        have ha'' : ∑ p : F, a' p * hc m p.1 = 0 := Submodule.sub_mem _ ha
          (Submodule.smul_mem _ c (Submodule.span_le.2 (pairSyzGen_subset_syzygy m F) hw_mem))
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨p₀, hp₀F⟩), ha'_p₀, zero_mul,
          zero_add] at ha''
        change ∑ q : F', u q * hc m q.1 = 0; rw [← ha'']
        exact Finset.sum_bij (fun (q : F') _ ↦ (⟨q.1, Finset.mem_of_mem_erase q.2⟩ : F))
          (fun q _ ↦ Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 q.2).1
            (congrArg (Subtype.val : F → MvPolynomial σ R) h), Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Subtype.ext (congrArg (Subtype.val : F → MvPolynomial σ R) h))
          (fun r hr ↦ ⟨⟨r.1, Finset.mem_erase.2 ⟨fun h ↦ (Finset.mem_erase.1 hr).1 (Subtype.ext h),
            r.2⟩⟩, Finset.mem_univ _, rfl⟩) fun _ _ ↦ rfl
      let liftF' : (F' → R) →ₗ[R] (F → R) :=
        { toFun := fun v r ↦ if hr : r.1 ∈ F' then v ⟨r.1, hr⟩ else 0
          map_add' := fun _ _ ↦ by ext r; by_cases hr : r.1 ∈ F' <;> simp [hr]
          map_smul' := fun _ _ ↦ by ext r; by_cases hr : r.1 ∈ F' <;> simp [hr] }
      have hlift_mem : ∀ v ∈ Submodule.span R (pairSyzGen m F'),
          liftF' v ∈ Submodule.span R (pairSyzGen m F) := fun v hv ↦ by
        refine Submodule.span_induction (fun _ ⟨p', q', hpq', h⟩ ↦ ?_) (by simp)
          (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact Submodule.add_mem _ hx hy)
          (fun s _ _ hx ↦ by rw [map_smul]; exact Submodule.smul_mem _ s hx) hv
        subst h; let pF : F := ⟨p'.1, Finset.mem_of_mem_erase p'.2⟩
        let qF : F := ⟨q'.1, Finset.mem_of_mem_erase q'.2⟩
        have hpqF : pF ≠ qF :=
          fun h ↦ hpq' (Subtype.ext (congrArg (Subtype.val : F → MvPolynomial σ R) h))
        rw [show liftF' (pairSyzVec m F' p' q') = pairSyzVec m F pF qF by
          ext r; dsimp only [liftF', LinearMap.coe_mk, AddHom.coe_mk]; by_cases hr : r.1 ∈ F'
          · simp only [hr, ↓reduceDIte, pairSyzVec, hpq', hpqF, ↓reduceIte, Subtype.ext_iff]; rfl
          · simp [hr, pairSyzVec, hpqF, show r ≠ pF from fun h ↦ hr (h ▸ p'.2),
              show r ≠ qF from fun h ↦ hr (h ▸ q'.2)]]
        exact Submodule.subset_span ⟨pF, qF, hpqF, rfl⟩
      rw [show a = liftF' u + c • w by
        have ha'_eq : a' = liftF' u := by
          ext r; dsimp only [liftF', LinearMap.coe_mk, AddHom.coe_mk, u]; by_cases hr : r.1 ∈ F'
          · simp [hr]
          · simp [show r = ⟨p₀, hp₀F⟩ from Subtype.ext (by
              by_contra hne; exact hr (Finset.mem_erase.2 ⟨hne, r.2⟩)), ha'_p₀]
        rw [← ha'_eq]; dsimp only [a']; abel]
      exact Submodule.add_mem _ (hlift_mem u (ih F' hF'nz hF'card hu_syz))
        (Submodule.smul_mem _ c hw_mem)

omit [IsPrincipalIdealRing R] in
/-- For any two nonzero elements `a, b : R` in a PID (including `a = b`), the singleton
`{⟨lcm(a, b)/a, -lcm(a, b)/b⟩}` generates the syzygy module
`{v : Fin 2 → R | v 0 * a + v 1 * b = 0}` (Section 7, line 208). -/
theorem pid_pair_syzygy_span {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    Submodule.span R
      {![Classical.choose (dvd_lcm_left a b), -(Classical.choose (dvd_lcm_right a b))]} =
    pairSyzygySubmodule a b := by
  set k₁ : R := Classical.choose (dvd_lcm_left a b)
  set k₂ : R := Classical.choose (dvd_lcm_right a b)
  have hk₁ : GCDMonoid.lcm a b = a * k₁ := Classical.choose_spec (dvd_lcm_left a b)
  have hk₂ : GCDMonoid.lcm a b = b * k₂ := Classical.choose_spec (dvd_lcm_right a b)
  refine le_antisymm (Submodule.span_le.2 fun v hv ↦ ?_) fun v hv ↦ ?_
  · rw [Set.mem_singleton_iff.1 hv, SetLike.mem_coe, mem_pairSyzygySubmodule_iff]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_mul]
    rw [mul_comm k₁ a, ← hk₁, mul_comm k₂ b, ← hk₂, add_neg_cancel]
  · rw [mem_pairSyzygySubmodule_iff] at hv
    have hva_eq : v 0 * a = b * (-v 1) := by
      rw [eq_neg_of_add_eq_zero_left hv, mul_comm (v 1) b, mul_neg]
    have hlcm_dvd : GCDMonoid.lcm a b ∣ v 0 * a :=
      lcm_dvd ⟨v 0, mul_comm (v 0) a⟩ ⟨-v 1, hva_eq⟩
    have hk₁_dvd : k₁ ∣ v 0 := by
      rw [hk₁, mul_comm a k₁] at hlcm_dvd
      exact (mul_dvd_mul_iff_right ha).1 hlcm_dvd
    obtain ⟨c, hc0⟩ := hk₁_dvd
    have hc1 : v 1 = c * (-k₂) := mul_left_cancel₀ hb <| by
      rw [mul_comm b (v 1), eq_neg_of_add_eq_zero_right hv, hc0]
      calc -(k₁ * c * a) = -(c * (a * k₁)) := by ring
        _ = -(c * (b * k₂)) := by rw [← hk₁, hk₂]
        _ = b * (c * (-k₂)) := by ring
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    ext i
    fin_cases i <;> simp [hc0, hc1, mul_comm]

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma choose_dvd_lcm_left_congr {a₁ a₂ b₁ b₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    Classical.choose (dvd_lcm_left a₁ b₁) = Classical.choose (dvd_lcm_left a₂ b₂) := by
  subst ha hb; rfl

omit [IsDomain R] [IsPrincipalIdealRing R] in
private lemma choose_dvd_lcm_right_congr {a₁ a₂ b₁ b₂ : R} (ha : a₁ = a₂) (hb : b₁ = b₂) :
    Classical.choose (dvd_lcm_right a₁ b₁) = Classical.choose (dvd_lcm_right a₂ b₂) := by
  subst ha hb; rfl

/-- Over a PID `R`, for any finite indexed family `c : ι → R` of nonzero elements (allowing
repeated values `c i = c j` at distinct indices `i ≠ j`), the pairwise syzygies supported on
`{i, j}` (`i ≠ j`) span the full syzygy module `{v : ι → R | ∑ i, v i * c i = 0}`
(Section 7, lines 207–208). -/
theorem pid_finite_syzygy_span_pairwise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → R) (hc0 : ∀ i, c i ≠ 0) :
    Submodule.span R (indexedPairSyzGen c) = indexedSyzygySubmodule c := by
  classical
  let n : ℕ := Fintype.card ι
  let e : ι ≃ Fin n := Fintype.equivFin ι
  let m : MonomialOrder (Fin n) := MonomialOrder.lex
  let poly : ι → MvPolynomial (Fin n) R :=
    fun i ↦ MvPolynomial.monomial (Finsupp.single (e i) 1) (c i)
  have hpoly_ne : ∀ i, poly i ≠ 0 := fun i ↦ MvPolynomial.monomial_eq_zero.not.2 (hc0 i)
  have hpoly_ht : ∀ i, ht m (poly i) = Finsupp.single (e i) 1 := fun i ↦ by
    change m.degree (MvPolynomial.monomial (Finsupp.single (e i) 1) (c i)) =
      Finsupp.single (e i) 1
    rw [m.degree_monomial, ite_eq_right_iff.2 fun h ↦ False.elim (hc0 i h)]
  have hpoly_hc : ∀ i, hc m (poly i) = c i := fun i ↦ by
    rw [← coeff_ht m, hpoly_ht i, MvPolynomial.coeff_monomial,
      ite_eq_left_iff.2 fun h ↦ False.elim (h rfl)]
  have hpoly_inj : Function.Injective poly := fun i j hij ↦ by
    have hht := congrArg (ht m) hij
    rw [hpoly_ht i, hpoly_ht j] at hht
    exact e.injective ((Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)).1 hht)
  let F : Finset (MvPolynomial (Fin n) R) := Finset.univ.image poly
  have hF : ∀ p ∈ F, p ≠ 0 := fun p hp ↦ by
    rcases Finset.mem_image.1 hp with ⟨i, _, rfl⟩
    exact hpoly_ne i
  let eqv : ι ≃ F :=
    { toFun := fun i ↦ ⟨poly i, Finset.mem_image_of_mem poly (Finset.mem_univ i)⟩
      invFun := fun p ↦ Classical.choose (Finset.mem_image.1 p.2)
      left_inv := fun i ↦
        hpoly_inj (Classical.choose_spec (Finset.mem_image.1
          (Finset.mem_image_of_mem poly (Finset.mem_univ i)))).2
      right_inv := fun p ↦
        Subtype.ext (Classical.choose_spec (Finset.mem_image.1 p.2)).2 }
  let Φ : (F → R) ≃ₗ[R] (ι → R) :=
    { toFun := fun v i ↦ v (eqv i)
      invFun := fun w p ↦ w (eqv.symm p)
      left_inv := fun v ↦ funext fun p ↦ by simp
      right_inv := fun w ↦ funext fun i ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hvec : ∀ i j : ι, Φ (pairSyzVec m F (eqv i) (eqv j)) = indexedPairSyzVec c i j := by
    intro i j; ext r
    change pairSyzVec m F (eqv i) (eqv j) (eqv r) = indexedPairSyzVec c i j r
    simp only [pairSyzVec, indexedPairSyzVec_apply, eqv.apply_eq_iff_eq]
    split_ifs
    · rfl
    · exact choose_dvd_lcm_left_congr (hpoly_hc i) (hpoly_hc j)
    · exact congrArg Neg.neg (choose_dvd_lcm_right_congr (hpoly_hc i) (hpoly_hc j))
    · rfl
  have himage : ((Φ : (F → R) →ₗ[R] (ι → R)) '' pairSyzGen m F) = indexedPairSyzGen c := by
    ext v; simp only [Set.mem_image, LinearEquiv.coe_coe, pairSyzGen, mem_indexedPairSyzGen_iff]
    constructor
    · rintro ⟨w, ⟨p, q, hpq, rfl⟩, rfl⟩
      refine ⟨eqv.symm p, eqv.symm q, fun h ↦ hpq (eqv.symm.injective h), ?_⟩
      simpa using hvec (eqv.symm p) (eqv.symm q)
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨pairSyzVec m F (eqv i) (eqv j),
        ⟨eqv i, eqv j, fun h ↦ hij (eqv.injective h), rfl⟩, hvec i j⟩
  have hsum : ∀ u : F → R, ∑ p : F, u p * hc m p.1 = ∑ i : ι, u (eqv i) * c i := fun u ↦
    Fintype.sum_equiv eqv.symm (fun p ↦ u p * hc m p.1) (fun i ↦ u (eqv i) * c i) fun p ↦ by
      have hp : (p : MvPolynomial (Fin n) R) = poly (eqv.symm p) :=
        congrArg Subtype.val (eqv.apply_symm_apply p).symm
      rw [eqv.apply_symm_apply p, hp, hpoly_hc]
  have hmap_sub : Submodule.map (Φ : (F → R) →ₗ[R] (ι → R)) (headCoeffSyzygySubmodule m F) =
      indexedSyzygySubmodule c := by
    ext v; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_indexedSyzygySubmodule_iff]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact (hsum w).symm.trans hw
    · intro hv
      refine ⟨Φ.symm v, (hsum (Φ.symm v)).trans ?_, Φ.apply_symm_apply v⟩
      simpa [Φ] using hv
  rw [← himage, ← Submodule.map_span (Φ : (F → R) →ₗ[R] (ι → R)) (pairSyzGen m F),
    span_pairSyzGen_eq_headCoeffSyzygySubmodule m F hF, hmap_sub]

end PIDPairwiseSyzygies

section PIDSingletonGcd

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [NormalizedGCDMonoid R]

omit [IsDomain R] in
private lemma finset_gcd_mem_span (B : Finset R) : B.gcd id ∈ Ideal.span (B : Set R) := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | @insert a s _ ih =>
    rw [Finset.gcd_insert, id_eq]
    let g := Submodule.IsPrincipal.generator (Ideal.span ({a, s.gcd id} : Set R))
    have hg : Ideal.span {g} = Ideal.span ({a, s.gcd id} : Set R) :=
      Ideal.span_singleton_generator _
    rcases Ideal.mem_span_pair.1 (by
      rw [← hg, Ideal.mem_span_singleton]
      exact dvd_gcd (Ideal.mem_span_singleton.1 (hg ▸ Ideal.subset_span (by simp)))
        (Ideal.mem_span_singleton.1 (hg ▸ Ideal.subset_span (by simp))) :
      GCDMonoid.gcd a (s.gcd id) ∈ Ideal.span ({a, s.gcd id} : Set R)) with ⟨u, v, huv⟩
    rw [← huv]; exact Ideal.add_mem _ (Ideal.mul_mem_left _ u (Ideal.subset_span (by simp)))
      (Ideal.mul_mem_left _ v (Ideal.span_mono (Finset.coe_subset.2 (Finset.subset_insert a s)) ih))

omit [IsDomain R] in
/-- Over a PID `R`, the singleton `{B.gcd id}` (or `∅` when `B.gcd id = 0`) generates
`Ideal.span (B : Set R)` and forms a weak Gröbner basis with respect to any reduction system
`sys` on `R` (Section 7, lines 206–207). -/
theorem pid_singleton_gcd_weakGroebnerBasis [DecidableEq R] (sys : ReductionSystem R)
    (B : Finset R) :
    sys.IsWeakGroebnerBasis
      ((if B.gcd id = 0 then ∅ else {B.gcd id} : Finset R) : Set R)
      (Ideal.span (B : Set R)) := by
  have hspan_gcd : Ideal.span ({B.gcd id} : Set R) = Ideal.span (B : Set R) :=
    le_antisymm ((Ideal.span_singleton_le_iff_mem _).2 (finset_gcd_mem_span B))
      (Ideal.span_le.2 fun b hb ↦ Ideal.mem_span_singleton.2 (Finset.gcd_dvd hb))
  by_cases hg0 : B.gcd id = 0
  · simp only [hg0, ↓reduceIte, Finset.coe_empty, ← hspan_gcd, Ideal.span_singleton_eq_bot.2 rfl]
    exact ⟨Set.empty_subset _, Ideal.span_empty, fun a ha ↦ by rw [Ideal.mem_bot.1 ha]⟩
  · simp only [hg0, ↓reduceIte, Finset.coe_singleton, ← hspan_gcd]
    exact ⟨Ideal.subset_span, rfl, fun a ha ↦
      sys.redStar_zero_of_dvd (Set.mem_singleton _) (Ideal.mem_span_singleton.1 ha)⟩

/-- Weak Gröbner oracle on a PID `R` sending a finite set `B` to `∅` when `gcd(B) = 0` and
`{gcd(B)}` otherwise (Section 7, lines 206–207). -/
noncomputable def pidGcdOracle (sys : ReductionSystem R) : WeakGroebnerOracle sys where
  groebner B := by classical exact if B.gcd id = 0 then ∅ else {B.gcd id}
  isWeakGroebnerBasis B := by classical convert pid_singleton_gcd_weakGroebnerBasis sys B

end PIDSingletonGcd

end Papers.arxiv_2306_09602
