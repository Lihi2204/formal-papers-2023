module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Chen, Cassandra Marcussen, "Uniformity
   Testing over Hypergrids with Subcube Conditioning", arXiv:2302.09013 (v2),
   https://arxiv.org/abs/2302.09013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09013.DyadicBucketing

/-!
# Case 2 (Even Edges) Bias Lower Bound via Hypergraph Fiber-Peeling

Formalization of the Case 2 analysis (Section 4.5, `main.tex:1266-1392`) of Xi Chen and Cassandra
Marcussen, *"Uniformity Testing over Hypergrids with Subcube Conditioning"*
(`arXiv:2302.09013v2`), repaired via hypergraph fiber-peeling (`FiberOrientation.lean`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Fiber bias lower bound (`fiber_lemma3_7_bias`)**: a clean scale-`κ` coordinate fiber along
  `π i` produces a pairwise coordinate bias of magnitude at least `1 / (4 * m_max^κ)`.
- **Repaired `IsTContributingEven` and `lemma3_12_repaired`**: bounds the bias contribution over
  the remaining coordinates `j ≠ i` by `< γ / m_max^(2κ + 1)` whenever all fiber extensions along
  `π i` are not `t`-contributing.
- **Active fiber cap (`cap_of_not_tContributing`)**: caps the number of active clean scale-`κ`
  coordinates at `max 1 ⌈32 * d / m_max⌉₊`.
- **Case 2 expectation bound (`lemma3_1_case2`)**: combines `prob_le_mul_of_isCleanScaleFiber` and
  `fiber_lemma3_4` in a hypergraph fiber-peeling subtraction argument to lower-bound the sum of
  expected `t`- and `(t + 1)`-restricted bias norms by
  `(α / (2^36 * m_max^5 * L_nmα^7)) * (t / n)`.

## Main declarations

- `Papers.arxiv_2302_09013.fiber_lemma3_7_bias`
- `Papers.arxiv_2302_09013.IsTContributingEven`,
  `Papers.arxiv_2302_09013.isTContributingEven_def`,
  `Papers.arxiv_2302_09013.isTContributingEven_iff`
- `Papers.arxiv_2302_09013.lemma3_12_repaired`
- `Papers.arxiv_2302_09013.cap_of_not_tContributing`
- `Papers.arxiv_2302_09013.lemma3_1_case2`

## Source correspondence

- Lemma `\label{Lemma3.7}` (`main.tex:1078-1094`, fiber bias version): `fiber_lemma3_7_bias`.
- Definition `\label{def:t-contributing-even-case}` and Lemma `\label{Lemma3.12}`
  (`main.tex:1277-1302`): `IsTContributingEven`, `lemma3_12_repaired`.
- Section 4.5 (`main.tex:1304-1391`): `cap_of_not_tContributing`, `lemma3_1_case2`.

## Formalization Notes

In `main.tex:1292-1297`, `Lemma3.12` wrote the restricted bias `μ_{π(j)}^{c,d}(p_{|ρ(π, y)})` as a
`(c, d)`-independent mixture over `a` with weights
`Pr[x_{π(i)} = a | x_{S(π)ᶜ} = y_{S(π)ᶜ}]`; in general the normalization depends on `(c, d)`, so
bounding each `(c, d)` entry via the maximum over `a` incurs a factor of `m_max`
(`γ / m_max^(2κ+1)` in `lemma3_12_repaired` and `max 1 ⌈32d/m_max⌉₊` in
`cap_of_not_tContributing`), while hypergraph fiber-peeling replaces the `O(m_max^3)` subtraction
factor by `2 * d * (m_max + 1)` in `lemma3_1_case2`.
-/

public section

namespace Papers.arxiv_2302_09013

open Finset ProbabilityTheory
open scoped BigOperators

/-! ### 1. Private restriction marginal and coordinate-bias identities -/

section MarginalAndBiasHelpers

private lemma mem_stars_seqRestriction_self {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (i : Fin (t + 1)) :
    π i ∈ stars (seqRestriction π y) := by
  simp [mem_seqSet_iff]

private lemma mem_compl_seqSet_punctureSeq {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : CoordSeq (t + 1) ι) (i : Fin (t + 1)) :
    π i ∈ (seqSet (punctureSeq π i))ᶜ := by
  simp [seqSet_punctureSeq]

private lemma mem_stars_seqRestriction_punctureSeq {t : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m)
    {i j : Fin (t + 1)} (hij : j ≠ i) :
    π j ∈ stars (seqRestriction (punctureSeq π i) y) := by
  simp [seqSet_punctureSeq, π.injective.ne hij, mem_seqSet_iff]

private lemma mem_stars_seqRestriction_of_puncture {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} {π : CoordSeq (t + 1) ι} {y y' : Hypergrid m} {i : Fin (t + 1)} {k : ι}
    (hk : k ∈ stars (seqRestriction (punctureSeq π i) y')) :
    k ∈ stars (seqRestriction π y) := by
  rw [stars_seqRestriction, seqSet_punctureSeq, Finset.mem_erase] at hk
  rw [stars_seqRestriction]
  exact hk.2

private lemma mem_stars_puncture_of_ne {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} {π : CoordSeq (t + 1) ι} {y y' : Hypergrid m} {i : Fin (t + 1)} {k : ι}
    (hk : k ∈ stars (seqRestriction π y)) (hne : k ≠ π i) :
    k ∈ stars (seqRestriction (punctureSeq π i) y') := by
  rw [stars_seqRestriction] at hk
  rw [stars_seqRestriction, seqSet_punctureSeq, Finset.mem_erase]
  exact ⟨hne, hk⟩

private lemma restrictionOfCompl_punctureSeq_coordUpdate {t : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (i : Fin (t + 1))
    (hi : π i ∈ (seqSet (punctureSeq π i))ᶜ) (c : ZMod (m (π i))) :
    restrictionOfCompl (seqSet (punctureSeq π i))
        (coordUpdate (fun k : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y k.1) ⟨π i, hi⟩ c) =
      seqRestriction (punctureSeq π i) (coordUpdate y (π i) c) := by
  ext k
  rw [restrictionOfCompl_def, seqRestriction_def, mkRestriction_apply]
  dsimp only
  split_ifs with hk
  · rfl
  · by_cases hki : k = π i
    · subst hki; simp [coordUpdate_same]
    · have hne : (⟨k, Finset.mem_compl.mpr hk⟩ : ↥(seqSet (punctureSeq π i))ᶜ) ≠ ⟨π i, hi⟩ :=
        fun h ↦ hki (congrArg Subtype.val h)
      rw [coordUpdate_of_ne _ _ hne, coordUpdate_of_ne _ _ hki]

private lemma coordMarginal_condPMF_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m}
    (hpos : 0 < subgridMass p ρ) (r : stars ρ) (c : ZMod (m r.1)) :
    coordMarginal (condPMF p ρ) r c =
      (∑ v ∈ univ.filter (fun v : Hypergrid (fun s : stars ρ ↦ m s.1) ↦ v r = c),
        p.toProbDist (extendRestriction ρ v)) / subgridMass p ρ := by
  classical
  rw [coordMarginal_eq_sum_filter]
  simp_rw [toProbDist_condPMF_of_pos p hpos]
  rw [Finset.sum_div]

private lemma coordBias_condPMF_of_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) {ρ : Restriction m}
    (h0 : subgridMass p ρ = 0) (r : stars ρ) (c d : ZMod (m r.1)) :
    coordBias (condPMF p ρ) r c d = 0 := by
  rw [coordBias_def, condPMF_of_subgridMass_eq_zero p h0, coordMarginal_uniform,
    coordMarginal_uniform, sub_self, zero_div]

private lemma extendRestriction_seqRestriction_puncture_eq {t : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℕ} (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (i : Fin (t + 1))
    (a : ZMod (m (π i)))
    (v : Hypergrid (fun r : stars (seqRestriction π y) ↦ m r.1))
    (hv : v ⟨π i, mem_stars_seqRestriction_self π y i⟩ = a) :
    let ρa := seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)
    extendRestriction (seqRestriction π y) v =
      extendRestriction ρa (fun r : stars ρa ↦
        v ⟨r.1, mem_stars_seqRestriction_of_puncture r.2⟩) := by
  intro ρa
  ext k
  by_cases hk : k ∈ seqSet (punctureSeq π i)
  · have hk_punc : k ∈ stars ρa := by
      dsimp only [ρa]; rw [stars_seqRestriction]; exact hk
    have hk_full : k ∈ stars (seqRestriction π y) :=
      mem_stars_seqRestriction_of_puncture hk_punc
    rw [extendRestriction_mem_stars _ v ⟨k, hk_full⟩,
      extendRestriction_mem_stars ρa _ ⟨k, hk_punc⟩]
  · have hρa_some : ρa k = some (coordUpdate y (π i) a k) := by
      dsimp only [ρa]
      rw [seqRestriction_def, mkRestriction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk]
    rw [extendRestriction_eq_some ρa _ hρa_some]
    by_cases hki : k = π i
    · subst hki
      rw [coordUpdate_same, ← hv]
      exact extendRestriction_mem_stars _ v ⟨π i, mem_stars_seqRestriction_self π y i⟩
    · have hk_not : k ∉ seqSet π := by
        intro hmem; apply hk; rw [seqSet_punctureSeq, Finset.mem_erase]; exact ⟨hki, hmem⟩
      have hfull_some : seqRestriction π y k = some (y k) := by
        rw [seqRestriction_def, mkRestriction_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hk_not]
      rw [coordUpdate_of_ne y a hki]
      exact extendRestriction_eq_some _ v hfull_some

private lemma sum_filter_seqRestriction_pi_eq {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (c : ZMod (m (π i))) :
    ∑ v ∈ univ.filter (fun v : Hypergrid (fun r : stars (seqRestriction π y) ↦ m r.1) ↦
        v ⟨π i, mem_stars_seqRestriction_self π y i⟩ = c),
      p.toProbDist (extendRestriction (seqRestriction π y) v) =
    subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) c)) := by
  classical
  let ρ := seqRestriction π y
  let ρc := seqRestriction (punctureSeq π i) (coordUpdate y (π i) c)
  let φ : Hypergrid (fun r : stars ρ ↦ m r.1) → Hypergrid (fun r : stars ρc ↦ m r.1) :=
    fun v r ↦ v ⟨r.1, mem_stars_seqRestriction_of_puncture r.2⟩
  rw [subgridMass_def]
  refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_filter] at hv₁ hv₂
    ext ⟨s, hs⟩
    by_cases hsi : s = π i
    · subst hsi; exact hv₁.2.trans hv₂.2.symm
    · have hs_punc : s ∈ stars ρc := mem_stars_puncture_of_ne hs hsi
      exact congrFun heq ⟨s, hs_punc⟩
  · intro u _
    let v : Hypergrid (fun r : stars ρ ↦ m r.1) := fun s ↦
      if h : s.1 = π i then cast (congrArg (fun k ↦ ZMod (m k)) h.symm) c
      else u ⟨s.1, mem_stars_puncture_of_ne s.2 h⟩
    refine ⟨v, Finset.mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · dsimp only [v]; simp
    · ext ⟨s, hs⟩
      have hne : s ≠ π i := by
        change s ∈ stars (seqRestriction (punctureSeq π i) (coordUpdate y (π i) c)) at hs
        rw [stars_seqRestriction, seqSet_punctureSeq, Finset.mem_erase] at hs
        exact hs.1
      dsimp only [φ, v]; simp [hne]
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact congrArg p.toProbDist
      (extendRestriction_seqRestriction_puncture_eq π y i c v hv.2)

private lemma subgridMass_seqRestriction_eq_sum {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) :
    subgridMass p (seqRestriction π y) =
      ∑ a : ZMod (m (π i)),
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) := by
  classical
  rw [subgridMass_def, ← Finset.sum_fiberwise (s := univ)
    (g := fun v : Hypergrid (fun r : stars (seqRestriction π y) ↦ m r.1) ↦
      v ⟨π i, mem_stars_seqRestriction_self π y i⟩)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simpa using sum_filter_seqRestriction_pi_eq p π y i a

private lemma coordBias_seqRestriction_pi {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1))
    (hi_compl : π i ∈ (seqSet (punctureSeq π i))ᶜ)
    (hi_stars : π i ∈ stars (seqRestriction π y)) (c d : ZMod (m (π i))) :
    let T := seqSet (punctureSeq π i)
    let ℓ := projPMF Tᶜ p
    let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
    coordBias (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ c d =
      (ℓ.toProbDist (coordUpdate z ⟨π i, hi_compl⟩ c) -
          ℓ.toProbDist (coordUpdate z ⟨π i, hi_compl⟩ d)) /
        (ℓ.toProbDist (coordUpdate z ⟨π i, hi_compl⟩ c) +
          ℓ.toProbDist (coordUpdate z ⟨π i, hi_compl⟩ d)) := by
  intro T ℓ z
  have hmass_eq (a : ZMod (m (π i))) :
      ℓ.toProbDist (coordUpdate z ⟨π i, hi_compl⟩ a) =
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) := by
    dsimp only [ℓ, T, z]
    rw [toProbDist_projPMF_compl_eq_subgridMass,
      restrictionOfCompl_punctureSeq_coordUpdate π y i hi_compl a]
  rw [hmass_eq c, hmass_eq d]
  rcases (subgridMass_nonneg p (seqRestriction π y)).eq_or_lt with h0 | hpos
  · have hsum0 : ∑ a : ZMod (m (π i)),
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) = 0 := by
      rw [← subgridMass_seqRestriction_eq_sum]; exact h0.symm
    have hzero : ∀ a : ZMod (m (π i)),
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) = 0 :=
      fun a ↦ (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ subgridMass_nonneg _ _)).mp hsum0 a
        (mem_univ a)
    rw [coordBias_condPMF_of_zero p h0.symm, hzero c, hzero d, sub_self, zero_div]
  · rw [coordBias_def, coordMarginal_condPMF_of_pos p hpos ⟨π i, hi_stars⟩ c,
      coordMarginal_condPMF_of_pos p hpos ⟨π i, hi_stars⟩ d]
    change ((((∑ v ∈ univ.filter _, p.toProbDist (extendRestriction (seqRestriction π y) v)) /
        subgridMass p (seqRestriction π y)) - _) / _) = _
    rw [show ∑ v ∈ univ.filter (fun v : Hypergrid (fun s : stars (seqRestriction π y) ↦ m s.1) ↦
        v ⟨π i, hi_stars⟩ = c), p.toProbDist (extendRestriction (seqRestriction π y) v) =
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) c)) from
      sum_filter_seqRestriction_pi_eq p π y i c]
    rw [show ∑ v ∈ univ.filter (fun v : Hypergrid (fun s : stars (seqRestriction π y) ↦ m s.1) ↦
        v ⟨π i, hi_stars⟩ = d), p.toProbDist (extendRestriction (seqRestriction π y) v) =
        subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) d)) from
      sum_filter_seqRestriction_pi_eq p π y i d]
    let M := subgridMass p (seqRestriction π y)
    let Pc := subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) c))
    let Pd := subgridMass p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) d))
    change (Pc / M - Pd / M) / (Pc / M + Pd / M) = (Pc - Pd) / (Pc + Pd)
    by_cases hsum : Pc + Pd = 0
    · have hsum' : Pc / M + Pd / M = 0 := by rw [← add_div, hsum, zero_div]
      rw [hsum, hsum', div_zero, div_zero]
    · rw [← sub_div, ← add_div, div_div_div_cancel_right₀ hpos.ne']

private lemma sum_filter_seqRestriction_pj_eq {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) {i j : Fin (t + 1)} (hij : j ≠ i) (u : ZMod (m (π j))) :
    ∑ v ∈ univ.filter (fun v : Hypergrid (fun r : stars (seqRestriction π y) ↦ m r.1) ↦
        v ⟨π j, mem_stars_seqRestriction_self π y j⟩ = u),
      p.toProbDist (extendRestriction (seqRestriction π y) v) =
    ∑ a : ZMod (m (π i)),
      ∑ w ∈ univ.filter (fun w : Hypergrid (fun r : stars (seqRestriction (punctureSeq π i)
          (coordUpdate y (π i) a)) ↦ m r.1) ↦
        w ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ = u),
        p.toProbDist
          (extendRestriction (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) w) := by
  classical
  let ρ := seqRestriction π y
  rw [← Finset.sum_fiberwise (s := univ.filter (fun v : Hypergrid (fun r : stars ρ ↦ m r.1) ↦
      v ⟨π j, mem_stars_seqRestriction_self π y j⟩ = u))
    (g := fun v ↦ v ⟨π i, mem_stars_seqRestriction_self π y i⟩)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let ρa := seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)
  let φ : Hypergrid (fun r : stars ρ ↦ m r.1) → Hypergrid (fun r : stars ρa ↦ m r.1) :=
    fun v r ↦ v ⟨r.1, mem_stars_seqRestriction_of_puncture r.2⟩
  refine Finset.sum_bij (fun v _ ↦ φ v) ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_filter, Finset.mem_filter] at hv
    exact Finset.mem_filter.mpr ⟨mem_univ _, hv.1.2⟩
  · intro v₁ hv₁ v₂ hv₂ heq
    rw [Finset.mem_filter] at hv₁ hv₂
    ext ⟨s, hs⟩
    by_cases hsi : s = π i
    · subst hsi; exact hv₁.2.trans hv₂.2.symm
    · have hs_punc : s ∈ stars ρa := mem_stars_puncture_of_ne hs hsi
      exact congrFun heq ⟨s, hs_punc⟩
  · intro w hw
    rw [Finset.mem_filter] at hw
    let v : Hypergrid (fun r : stars ρ ↦ m r.1) := fun s ↦
      if h : s.1 = π i then cast (congrArg (fun k ↦ ZMod (m k)) h.symm) a
      else w ⟨s.1, mem_stars_puncture_of_ne s.2 h⟩
    have hvj : v ⟨π j, mem_stars_seqRestriction_self π y j⟩ = u := by
      have hne : π j ≠ π i := π.injective.ne hij
      dsimp only [v]; simp [hne, hw.2]
    have hvi : v ⟨π i, mem_stars_seqRestriction_self π y i⟩ = a := by dsimp only [v]; simp
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, hvj⟩, hvi⟩, ?_⟩
    ext ⟨s, hs⟩
    have hne : s ≠ π i := by
      change s ∈ stars (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)) at hs
      rw [stars_seqRestriction, seqSet_punctureSeq, Finset.mem_erase] at hs
      exact hs.1
    dsimp only [φ, v]; simp [hne]
  · intro v hv
    rw [Finset.mem_filter] at hv
    exact congrArg p.toProbDist
      (extendRestriction_seqRestriction_puncture_eq π y i a v hv.2)

private lemma abs_coordBias_seqRestriction_le_sup {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) {i j : Fin (t + 1)} (hij : j ≠ i) (c d : ZMod (m (π j))) :
    |coordBias (condPMF p (seqRestriction π y)) ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d| ≤
      Finset.univ.sup' Finset.univ_nonempty (fun a : ZMod (m (π i)) ↦
        |coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
          ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ c d|) := by
  classical
  let ρ := seqRestriction π y
  let ρa (a : ZMod (m (π i))) := seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)
  let μ (a : ZMod (m (π i))) : ℝ :=
    coordBias (condPMF p (ρa a)) ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ c d
  let M_sup : ℝ := Finset.univ.sup' Finset.univ_nonempty fun a ↦ |μ a|
  have hM_nn : 0 ≤ M_sup :=
    (abs_nonneg _).trans (Finset.le_sup' (fun a ↦ |μ a|) (mem_univ (0 : ZMod (m (π i)))))
  rcases (subgridMass_nonneg p ρ).eq_or_lt with h0 | hpos
  · rw [coordBias_condPMF_of_zero p h0.symm, abs_zero]; exact hM_nn
  · let Q (a : ZMod (m (π i))) (u : ZMod (m (π j))) : ℝ :=
      ∑ w ∈ univ.filter (fun w : Hypergrid (fun r : stars (ρa a) ↦ m r.1) ↦
          w ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ = u),
        p.toProbDist (extendRestriction (ρa a) w)
    have hQ_nn (a u) : 0 ≤ Q a u :=
      Finset.sum_nonneg fun _ _ ↦ p.toProbDist_nonneg _
    have hrel (a : ZMod (m (π i))) : Q a c - Q a d = (Q a c + Q a d) * μ a := by
      rcases (subgridMass_nonneg p (ρa a)).eq_or_lt with ha0 | hapos
      · have hQ0 (u : ZMod (m (π j))) : Q a u = 0 := by
          refine le_antisymm ?_ (hQ_nn a u)
          calc Q a u ≤ ∑ w : Hypergrid (fun r : stars (ρa a) ↦ m r.1),
                p.toProbDist (extendRestriction (ρa a) w) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  fun _ _ _ ↦ p.toProbDist_nonneg _
            _ = subgridMass p (ρa a) := (subgridMass_def p (ρa a)).symm
            _ = 0 := ha0.symm
        rw [hQ0 c, hQ0 d, sub_self, add_zero, zero_mul]
      · dsimp only [μ]
        rw [coordBias_def,
          coordMarginal_condPMF_of_pos p hapos
            ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ c,
          coordMarginal_condPMF_of_pos p hapos
            ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hij⟩ d]
        change (Q a c - Q a d) = (Q a c + Q a d) *
          ((Q a c / subgridMass p (ρa a) - Q a d / subgridMass p (ρa a)) /
            (Q a c / subgridMass p (ρa a) + Q a d / subgridMass p (ρa a)))
        by_cases hsum : Q a c + Q a d = 0
        · have hc0 : Q a c = 0 := by linarith [hQ_nn a c, hQ_nn a d]
          have hd0 : Q a d = 0 := by linarith [hQ_nn a c, hQ_nn a d]
          rw [hc0, hd0, sub_self, add_zero, zero_mul]
        · field_simp [hapos.ne', hsum]
    rw [coordBias_def,
      coordMarginal_condPMF_of_pos p hpos ⟨π j, mem_stars_seqRestriction_self π y j⟩ c,
      coordMarginal_condPMF_of_pos p hpos ⟨π j, mem_stars_seqRestriction_self π y j⟩ d]
    have hSc : ∑ v ∈ univ.filter (fun v : Hypergrid (fun r : stars ρ ↦ m r.1) ↦
        v ⟨π j, mem_stars_seqRestriction_self π y j⟩ = c),
        p.toProbDist (extendRestriction ρ v) = ∑ a, Q a c :=
      sum_filter_seqRestriction_pj_eq p π y hij c
    have hSd : ∑ v ∈ univ.filter (fun v : Hypergrid (fun r : stars ρ ↦ m r.1) ↦
        v ⟨π j, mem_stars_seqRestriction_self π y j⟩ = d),
        p.toProbDist (extendRestriction ρ v) = ∑ a, Q a d :=
      sum_filter_seqRestriction_pj_eq p π y hij d
    change |((∑ v ∈ _, _) / subgridMass p ρ - (∑ v ∈ _, _) / subgridMass p ρ) /
        ((∑ v ∈ _, _) / subgridMass p ρ + (∑ v ∈ _, _) / subgridMass p ρ)| ≤ M_sup
    rw [hSc, hSd]
    let W := ∑ a : ZMod (m (π i)), (Q a c + Q a d)
    have hW_nn : 0 ≤ W := Finset.sum_nonneg fun a _ ↦ add_nonneg (hQ_nn a c) (hQ_nn a d)
    rcases hW_nn.eq_or_lt with hW0 | hWpos
    · have hW0' : W = 0 := hW0.symm
      have hsum_cd : (∑ a, Q a c) / subgridMass p ρ + (∑ a, Q a d) / subgridMass p ρ = 0 := by
        rw [← add_div, ← Finset.sum_add_distrib]
        change W / subgridMass p ρ = 0
        rw [hW0', zero_div]
      rw [hsum_cd, div_zero, abs_zero]; exact hM_nn
    · have hquot : ((∑ a, Q a c) / subgridMass p ρ - (∑ a, Q a d) / subgridMass p ρ) /
          ((∑ a, Q a c) / subgridMass p ρ + (∑ a, Q a d) / subgridMass p ρ) =
          (∑ a, (Q a c + Q a d) * μ a) / W := by
        have hsub : (∑ a, Q a c) - (∑ a, Q a d) = ∑ a, (Q a c + Q a d) * μ a := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ ↦ hrel a
        have hadd : (∑ a, Q a c) + (∑ a, Q a d) = W := Finset.sum_add_distrib.symm
        rw [← sub_div, ← add_div, div_div_div_cancel_right₀ hpos.ne', hsub, hadd]
      rw [hquot, abs_div, abs_of_pos hWpos, div_le_iff₀ hWpos]
      calc |∑ a, (Q a c + Q a d) * μ a|
          ≤ ∑ a, |(Q a c + Q a d) * μ a| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, (Q a c + Q a d) * |μ a| := Finset.sum_congr rfl fun a _ ↦ by
            rw [abs_mul, abs_of_nonneg (add_nonneg (hQ_nn a c) (hQ_nn a d))]
        _ ≤ ∑ a, (Q a c + Q a d) * M_sup := Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b ↦ |μ b|) (mem_univ a))
              (add_nonneg (hQ_nn a c) (hQ_nn a d))
        _ = M_sup * W := by rw [← Finset.sum_mul, mul_comm]

end MarginalAndBiasHelpers

/-! ### 2. Fiber bias lower bound (`fiber_lemma3_7_bias`) -/

section FiberBiasLowerBound

/-- Fiber bias lower bound (`Lemma3.7`, fiber version): if the coordinate-`π i` fiber of
`y_{seqSet (punctureSeq π i)ᶜ}` in `projPMF (seqSet (punctureSeq π i))ᶜ p` is a clean scale-`κ`
fiber, then some value `b : ZMod (m (π i))` achieves coordinate bias at least `1 / (4 * m_max^κ)`
against `y (π i)` in `condPMF p (seqRestriction π y)`. -/
theorem fiber_lemma3_7_bias {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (κ : ℕ)
    {hi_compl : π i ∈ (seqSet (punctureSeq π i))ᶜ}
    (hi_stars : π i ∈ stars (seqRestriction π y))
    (hcl : isCleanScaleFiber (maxSide m) (projPMF (seqSet (punctureSeq π i))ᶜ p) κ
      ⟨π i, hi_compl⟩ (fun j : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y j.1)) :
    ∃ b : ZMod (m (π i)),
      1 / (4 * (maxSide m : ℝ) ^ κ) ≤
        |coordBias (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ b (y (π i))| := by
  let T := seqSet (punctureSeq π i)
  let ℓ := projPMF Tᶜ p
  let z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1) := fun j ↦ y j.1
  let i_bar : ↥(Tᶜ : Finset ι) := ⟨π i, hi_compl⟩
  have hm_real : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < maxSide m := by linarith
  have hpy_pos : 0 < ℓ.toProbDist z := pos_of_isCleanScaleFiber hcl
  obtain ⟨a₀, b₀, hab₀, hsc₀⟩ := (isCleanScaleFiber_iff.mp hcl).2.2.1
  have hord : ∃ a b : ZMod (m (π i)),
      ℓ.toProbDist (coordUpdate z i_bar b) < ℓ.toProbDist (coordUpdate z i_bar a) ∧
        isScaleEdge (maxSide m) ℓ κ (coordUpdate z i_bar a) (coordUpdate z i_bar b) := by
    have hne := (isEvenEdge_iff.mp (isScaleEdge_iff.mp hsc₀).2.1).2.1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b₀, a₀, hlt, isScaleEdge_symm hsc₀⟩
    · exact ⟨a₀, b₀, hgt, hsc₀⟩
  obtain ⟨a, b_lo, hlt_ab, hsc⟩ := hord
  let pa := ℓ.toProbDist (coordUpdate z i_bar a)
  let pb := ℓ.toProbDist (coordUpdate z i_bar b_lo)
  let py := ℓ.toProbDist z
  have pb_pos : 0 < pb := (pos_of_isEvenEdge (isScaleEdge_iff.mp hsc).2.1).2
  have pa_pos : 0 < pa := pb_pos.trans hlt_ab
  have hlow : (maxSide m : ℝ) ^ (-(κ : ℤ)) < (pa - pb) / pa := by
    have hw := (isScaleEdge_iff.mp hsc).2.2.1
    rwa [edgeWeight_def, max_eq_left hlt_ab.le, abs_of_pos (sub_pos.mpr hlt_ab)] at hw
  have hpow_pos : (0 : ℝ) < (maxSide m : ℝ) ^ κ := pow_pos hm_pos κ
  have hstep : 1 / (4 * (maxSide m : ℝ) ^ κ) < (pa - pb) / (4 * pa) := by
    rw [zpow_neg, zpow_natCast, ← one_div] at hlow
    calc 1 / (4 * (maxSide m : ℝ) ^ κ) = (1 / (maxSide m : ℝ) ^ κ) / 4 := by ring
      _ < ((pa - pb) / pa) / 4 := div_lt_div_of_pos_right hlow (by norm_num)
      _ = (pa - pb) / (4 * pa) := by ring
  have hbias_eq (c : ZMod (m (π i))) :
      coordBias (condPMF p (seqRestriction π y)) ⟨π i, hi_stars⟩ c (y (π i)) =
        (ℓ.toProbDist (coordUpdate z i_bar c) - py) /
          (ℓ.toProbDist (coordUpdate z i_bar c) + py) := by
    have hzy : coordUpdate z i_bar (y (π i)) = z := by
      have heq : z i_bar = y (π i) := rfl
      rw [← heq, coordUpdate_eq_self]
    simpa [T, ℓ, z, i_bar, py, hzy] using coordBias_seqRestriction_pi p π y i hi_compl hi_stars c
      (y (π i))
  rcases le_or_gt py ((pa + pb) / 2) with hpy_le | hpy_gt
  · refine ⟨a, ?_⟩
    rw [hbias_eq a]
    have hnum_ge : (pa - pb) / 2 ≤ pa - py := by linarith
    have hden_le : pa + py ≤ 2 * pa := by linarith
    have hden_pos : 0 < pa + py := by positivity
    have hge : (pa - pb) / (4 * pa) ≤ (pa - py) / (pa + py) := by
      rw [div_le_div_iff₀ (by positivity) hden_pos]
      nlinarith [sub_pos.mpr hlt_ab]
    have hnn : 0 ≤ (pa - py) / (pa + py) := div_nonneg (by linarith) hden_pos.le
    rw [abs_of_nonneg hnn]
    exact hstep.le.trans hge
  · refine ⟨b_lo, ?_⟩
    rw [hbias_eq b_lo]
    have hden_pos : 0 < pb + py := by positivity
    have habs : |(pb - py) / (pb + py)| = (py - pb) / (py + pb) := by
      rw [abs_div, abs_of_pos hden_pos, abs_of_neg (by linarith), neg_sub, add_comm pb py]
    rw [habs]
    have h1 : (pa - pb) / (pa + 3 * pb) ≤ (py - pb) / (py + pb) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pb_pos]
    have h2 : (pa - pb) / (4 * pa) ≤ (pa - pb) / (pa + 3 * pb) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by linarith)
    exact hstep.le.trans (h2.trans h1)

end FiberBiasLowerBound

/-! ### 3. Repaired `IsTContributingEven`, `lemma3_12_repaired`, and `cap_of_not_tContributing` -/

section RepairedLemma312AndCap

/-- A restriction `ρ` is `t`-contributing in the even-edges case at scale `κ` and threshold `γ` if
`√γ / (maxSide m) ^ (κ + 1) ≤ restrictedBiasNorm p ρ` (`Definition 14`, `main.tex:1277-1284`). -/
def IsTContributingEven {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ γ : ℕ) (ρ : Restriction m) : Prop :=
  √(γ : ℝ) / (maxSide m : ℝ) ^ (κ + 1) ≤ restrictedBiasNorm p ρ

/-- Definitional formula for `IsTContributingEven`. -/
lemma isTContributingEven_def {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ γ : ℕ) (ρ : Restriction m) :
    IsTContributingEven p κ γ ρ =
      (√(γ : ℝ) / (maxSide m : ℝ) ^ (κ + 1) ≤ restrictedBiasNorm p ρ) := by rfl

/-- Characterization of `IsTContributingEven`. -/
@[simp, grind =]
lemma isTContributingEven_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {p : PMF (Hypergrid m)} {κ γ : ℕ} {ρ : Restriction m} :
    IsTContributingEven p κ γ ρ ↔
      √(γ : ℝ) / (maxSide m : ℝ) ^ (κ + 1) ≤ restrictedBiasNorm p ρ := by rfl

private lemma biasNormSq_seqRestriction_puncture_ge_sum {t : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m))
    (π : CoordSeq (t + 1) ι) (y : Hypergrid m) (i : Fin (t + 1)) (a : ZMod (m (π i))) :
    ∑ j ∈ Finset.univ.erase i, (if hji : j = i then 0 else
        ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
          (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
            ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2) ≤
      biasNormSq (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) := by
  let ρa := seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)
  rw [biasNormSq_def]
  refine le_of_eq ?_
  refine Finset.sum_bij (fun (j : Fin (t + 1)) (hj : j ∈ Finset.univ.erase i) ↦
      (⟨π j, mem_stars_seqRestriction_punctureSeq π _ (Finset.ne_of_mem_erase hj)⟩ : stars ρa))
    ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro j₁ _ j₂ _ heq; exact π.injective (congrArg Subtype.val heq)
  · intro ⟨r, hr⟩ _
    have hr' : r ∈ (seqSet π).erase (π i) := by
      simpa [ρa, stars_seqRestriction, seqSet_punctureSeq] using hr
    obtain ⟨hne, hj_mem⟩ := Finset.mem_erase.mp hr'
    obtain ⟨j, rfl⟩ := (mem_seqSet_iff π r).mp hj_mem
    refine ⟨j, Finset.mem_erase.mpr ⟨fun hji ↦ hne (congrArg π hji), mem_univ j⟩, rfl⟩
  · intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [hji]

private lemma biasNormSq_seqRestriction_eq_sum {t : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) :
    biasNormSq (condPMF p (seqRestriction π y)) =
      ∑ j : Fin (t + 1), ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
        (coordBias (condPMF p (seqRestriction π y))
          ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d) ^ 2 := by
  rw [biasNormSq_def]
  symm
  refine Finset.sum_bij (fun (j : Fin (t + 1)) _ ↦
      (⟨π j, mem_stars_seqRestriction_self π y j⟩ : stars (seqRestriction π y))) ?_ ?_ ?_ ?_
  · intro _ _; exact mem_univ _
  · intro j₁ _ j₂ _ heq; exact π.injective (congrArg Subtype.val heq)
  · intro ⟨r, hr⟩ _
    have hr' : r ∈ seqSet π := by simpa [stars_seqRestriction] using hr
    obtain ⟨j, rfl⟩ := (mem_seqSet_iff π r).mp hr'
    exact ⟨j, mem_univ j, rfl⟩
  · intro _ _; rfl

/-- Repaired Lemma `\ref{Lemma3.12}` (`main.tex:1286-1302`): if every fiber extension along `π i`
fails `IsTContributingEven p κ γ`, then the squared bias norm over the remaining coordinates
`j ∈ univ.erase i` is strictly less than `γ / maxSide m ^ (2 * κ + 1)`. -/
theorem lemma3_12_repaired {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (i : Fin (t + 1)) (κ γ : ℕ)
    (hnot : ∀ a : ZMod (m (π i)),
      ¬ IsTContributingEven p κ γ (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) :
    ∑ j ∈ Finset.univ.erase i, ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
        (coordBias (condPMF p (seqRestriction π y))
          ⟨π j, by simp [stars_seqRestriction, mem_seqSet_iff]⟩ c d) ^ 2 <
      (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := by
  have hm_real : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < maxSide m := by linarith
  let term (a : ZMod (m (π i))) (j : Fin (t + 1)) : ℝ :=
    if hji : j = i then 0
    else ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
      (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
        ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2
  have hpt_j (j : Fin (t + 1)) (hj : j ∈ Finset.univ.erase i) :
      ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d) ^ 2 ≤
        ∑ a : ZMod (m (π i)), term a j := by
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hcd (c d : ZMod (m (π j))) :
        (coordBias (condPMF p (seqRestriction π y))
            ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d) ^ 2 ≤
          ∑ a : ZMod (m (π i)),
            (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
              ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 := by
      let g (a : ZMod (m (π i))) : ℝ :=
        |coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
          ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d|
      have hsup := abs_coordBias_seqRestriction_le_sup p π y hji c d
      obtain ⟨a₀, _, ha₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty g
      have hle : |coordBias (condPMF p (seqRestriction π y))
          ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d| ≤ g a₀ := hsup.trans_eq ha₀
      calc (coordBias (condPMF p (seqRestriction π y))
              ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d) ^ 2
          = |coordBias (condPMF p (seqRestriction π y))
              ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d| ^ 2 := (sq_abs _).symm
        _ ≤ (g a₀) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hle 2
        _ = (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a₀)))
              ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 := sq_abs _
        _ ≤ ∑ a : ZMod (m (π i)),
              (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
                ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 :=
            Finset.single_le_sum (f := fun a : ZMod (m (π i)) ↦
              (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
                ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (mem_univ a₀)
    calc ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π j, mem_stars_seqRestriction_self π y j⟩ c d) ^ 2
        ≤ ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)), ∑ a : ZMod (m (π i)),
            (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
              ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 :=
          Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun d _ ↦ hcd c d
      _ = ∑ c : ZMod (m (π j)), ∑ a : ZMod (m (π i)), ∑ d : ZMod (m (π j)),
            (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
              ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ZMod (m (π i)), ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
            (coordBias (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
              ⟨π j, mem_stars_seqRestriction_punctureSeq π _ hji⟩ c d) ^ 2 :=
          Finset.sum_comm
      _ = ∑ a : ZMod (m (π i)), term a j := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp [term, hji]
  have hslice (a : ZMod (m (π i))) :
      biasNormSq (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) <
        (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 2) := by
    have ha := hnot a
    rw [isTContributingEven_iff, not_le, restrictedBiasNorm_def] at ha
    have hsq := pow_lt_pow_left₀ ha (biasNorm_nonneg _) (by norm_num : 2 ≠ 0)
    rw [sq_biasNorm, div_pow, Real.sq_sqrt (Nat.cast_nonneg γ), ← pow_mul,
      show (κ + 1) * 2 = 2 * κ + 2 by ring] at hsq
    exact hsq
  have hsum_a : ∑ a : ZMod (m (π i)),
      biasNormSq (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) <
      (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := by
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod (m (π i))))
      fun a _ ↦ hslice a
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at hlt
    have hm_le : (m (π i) : ℝ) ≤ maxSide m := by exact_mod_cast le_maxSide m (π i)
    have hle : (m (π i) : ℝ) * ((γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 2)) ≤
        (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := by
      calc (m (π i) : ℝ) * ((γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 2))
          ≤ (maxSide m : ℝ) * ((γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 2)) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
        _ = (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := by
            rw [pow_succ' _ (2 * κ + 1)]; field_simp [hm_pos.ne']
    exact hlt.trans_le hle
  calc ∑ j ∈ Finset.univ.erase i, ∑ c : ZMod (m (π j)), ∑ d : ZMod (m (π j)),
        (coordBias (condPMF p (seqRestriction π y))
          ⟨π j, by simp [stars_seqRestriction, mem_seqSet_iff]⟩ c d) ^ 2
      ≤ ∑ j ∈ Finset.univ.erase i, ∑ a : ZMod (m (π i)), term a j :=
        Finset.sum_le_sum fun j hj ↦ hpt_j j hj
    _ = ∑ a : ZMod (m (π i)), ∑ j ∈ Finset.univ.erase i, term a j := Finset.sum_comm
    _ ≤ ∑ a : ZMod (m (π i)),
          biasNormSq (condPMF p (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) :=
        Finset.sum_le_sum fun a _ ↦ biasNormSq_seqRestriction_puncture_ge_sum p π y i a
    _ < (γ : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := hsum_a

private lemma biasNormSq_ge_card_div_of_clean {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (κ : ℕ) (S : Finset (Fin (t + 1)))
    (hclean : ∀ i ∈ S, ∃ hi : π i ∈ (seqSet (punctureSeq π i))ᶜ,
      isCleanScaleFiber (maxSide m) (projPMF (seqSet (punctureSeq π i))ᶜ p) κ
        ⟨π i, hi⟩ (fun j : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y j.1)) :
    (S.card : ℝ) / (16 * (maxSide m : ℝ) ^ (2 * κ)) ≤
      biasNormSq (condPMF p (seqRestriction π y)) := by
  have hm_real : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < maxSide m := by linarith
  have hper (k : Fin (t + 1)) (hk : k ∈ S) :
      1 / (16 * (maxSide m : ℝ) ^ (2 * κ)) ≤
        ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, mem_stars_seqRestriction_self π y k⟩ c d') ^ 2 := by
    obtain ⟨hi_c, hcl⟩ := hclean k hk
    obtain ⟨b, hb⟩ := fiber_lemma3_7_bias p π y k κ (mem_stars_seqRestriction_self π y k) hcl
    have hsq := pow_le_pow_left₀ (by positivity) hb 2
    let g (c d' : ZMod (m (π k))) : ℝ :=
      (coordBias (condPMF p (seqRestriction π y))
        ⟨π k, mem_stars_seqRestriction_self π y k⟩ c d') ^ 2
    have hterm : g b (y (π k)) ≤ ∑ d' : ZMod (m (π k)), g b d' :=
      Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ (y (π k)))
    have houter : (∑ d' : ZMod (m (π k)), g b d') ≤
        ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)), g c d' :=
      Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ b)
    have hsq_eq : (1 / (4 * (maxSide m : ℝ) ^ κ)) ^ 2 =
        1 / (16 * (maxSide m : ℝ) ^ (2 * κ)) := by
      rw [div_pow, one_pow, mul_pow, ← pow_mul, mul_comm κ 2]; norm_num
    rw [hsq_eq, sq_abs] at hsq
    exact hsq.trans (hterm.trans houter)
  rw [biasNormSq_seqRestriction_eq_sum]
  calc (S.card : ℝ) / (16 * (maxSide m : ℝ) ^ (2 * κ))
      = ∑ _k ∈ S, (1 / (16 * (maxSide m : ℝ) ^ (2 * κ))) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ S, ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, mem_stars_seqRestriction_self π y k⟩ c d') ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ hper k hk
    _ ≤ ∑ k : Fin (t + 1), ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, mem_stars_seqRestriction_self π y k⟩ c d') ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Repaired upper bound on the number of active clean scale-`κ` coordinates in `S ⊆ univ` whose
fiber extensions all fail `IsTContributingEven p κ d`: `S.card ≤ max 1 ⌈32 * d / maxSide m⌉₊`. -/
theorem cap_of_not_tContributing {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (κ d : ℕ) (S : Finset (Fin (t + 1)))
    (hclean : ∀ i ∈ S, ∃ hi : π i ∈ (seqSet (punctureSeq π i))ᶜ,
      isCleanScaleFiber (maxSide m) (projPMF (seqSet (punctureSeq π i))ᶜ p) κ
        ⟨π i, hi⟩ (fun j : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y j.1))
    (hnot : ∀ i ∈ S, ∀ a : ZMod (m (π i)),
      ¬ IsTContributingEven p κ d (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) :
    S.card ≤ max 1 ⌈32 * (d : ℝ) / (maxSide m : ℝ)⌉₊ := by
  by_cases hle1 : S.card ≤ 1
  · exact hle1.trans (le_max_left _ _)
  · have hlt : 1 < S.card := Nat.lt_of_not_ge hle1
    obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hlt
    have hm_real : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
    have hm_pos : (0 : ℝ) < maxSide m := by linarith
    have hlb := biasNormSq_ge_card_div_of_clean p π y κ S hclean
    have hi_ub := lemma3_12_repaired p π y i κ d (hnot i hiS)
    have hj_ub := lemma3_12_repaired p π y j κ d (hnot j hjS)
    have hsplit : biasNormSq (condPMF p (seqRestriction π y)) ≤
        (∑ k ∈ Finset.univ.erase i, ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, by simp [stars_seqRestriction, mem_seqSet_iff]⟩ c d') ^ 2) +
        (∑ k ∈ Finset.univ.erase j, ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, by simp [stars_seqRestriction, mem_seqSet_iff]⟩ c d') ^ 2) := by
      rw [biasNormSq_seqRestriction_eq_sum, ← Finset.sum_erase_add _ _ (mem_univ i)]
      exact add_le_add le_rfl (Finset.single_le_sum
        (f := fun k : Fin (t + 1) ↦ ∑ c : ZMod (m (π k)), ∑ d' : ZMod (m (π k)),
          (coordBias (condPMF p (seqRestriction π y))
            ⟨π k, mem_stars_seqRestriction_self π y k⟩ c d') ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        (Finset.mem_erase.mpr ⟨hij, mem_univ i⟩))
    have hub : biasNormSq (condPMF p (seqRestriction π y)) <
        2 * (d : ℝ) / (maxSide m : ℝ) ^ (2 * κ + 1) := by
      have h := add_lt_add hi_ub hj_ub
      rw [← add_div, ← two_mul] at h
      exact hsplit.trans_lt h
    have hlt_card : (S.card : ℝ) < 32 * (d : ℝ) / (maxSide m : ℝ) := by
      have h1 := hlb.trans_lt hub
      have hpos_den : (0 : ℝ) < 16 * (maxSide m : ℝ) ^ (2 * κ) := by positivity
      have hmul := mul_lt_mul_of_pos_right h1 hpos_den
      rw [div_mul_cancel₀ _ hpos_den.ne'] at hmul
      refine hmul.trans_eq ?_
      rw [pow_succ' _ (2 * κ)]
      field_simp [hm_pos.ne']
      ring
    exact (Nat.lt_ceil.mpr hlt_card).le.trans (le_max_right _ _)

end RepairedLemma312AndCap

/-! ### 4. Fiber-peeling subtraction bound and `lemma3_1_case2` -/

section Case2ExpectationLowerBound

private lemma probEvent_le_add_of_subset {α : Type*} (μ : PMF α)
    {D A B : Finset α} (hsub : ∀ x ∈ D, x ∈ A ∨ x ∈ B) :
    probEvent μ D ≤ probEvent μ A + probEvent μ B := by
  classical
  rw [probEvent_def, probEvent_def, probEvent_def]
  calc ∑ x ∈ D, μ.toProbDist x
      ≤ ∑ x ∈ A ∪ B, μ.toProbDist x :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun x hx ↦ Finset.mem_union.mpr (hsub x hx))
          fun _ _ _ ↦ μ.toProbDist_nonneg _
    _ ≤ ∑ x ∈ A, μ.toProbDist x + ∑ x ∈ B, μ.toProbDist x := by
        rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union Finset.disjoint_sdiff]
        exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun _ _ _ ↦ μ.toProbDist_nonneg _)

private noncomputable def evenTContribSet {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι) :
    Finset (Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1)) := by
  classical exact univ.filter fun w ↦ IsTContributingEven p κ d (restrictionOfCompl T w)

private lemma mem_evenTContribSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (w : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1)) :
    w ∈ evenTContribSet p κ d T ↔ IsTContributingEven p κ d (restrictionOfCompl T w) := by
  classical simp [evenTContribSet]

private noncomputable def evenActiveSourceSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι) :
    Finset (Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1)) := by
  classical
  exact univ.filter fun z ↦
    d ≤ fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ z ∧
      fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ z ≤ 2 * d ∧
      ¬ IsTContributingEven p κ d (restrictionOfCompl T z)

private lemma mem_evenActiveSourceSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (z : Hypergrid (fun j : (Tᶜ : Finset ι) ↦ m j.1)) :
    z ∈ evenActiveSourceSet p κ d T ↔
      d ≤ fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ z ∧
        fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ z ≤ 2 * d ∧
        ¬ IsTContributingEven p κ d (restrictionOfCompl T z) := by
  classical simp [evenActiveSourceSet]

private noncomputable def evenFirstSet {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) :
    Finset (Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) := by
  classical
  exact univ.filter fun z ↦
    z ∈ evenActiveSourceSet p κ d T ∧ fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j

private lemma mem_evenFirstSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) (z : Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) :
    z ∈ evenFirstSet p κ d T j ↔
      z ∈ evenActiveSourceSet p κ d T ∧ fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j := by
  classical simp [evenFirstSet]

private noncomputable def evenSubtractedSet {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) :
    Finset (Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) := by
  classical
  exact univ.filter fun z ↦
    z ∈ evenActiveSourceSet p κ d T ∧
      fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j ∧
      ∃ c : ZMod (m j.1), coordUpdate z j c ∈ evenTContribSet p κ d T

private lemma mem_evenSubtractedSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) (z : Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) :
    z ∈ evenSubtractedSet p κ d T j ↔
      z ∈ evenActiveSourceSet p κ d T ∧
        fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j ∧
        ∃ c : ZMod (m j.1), coordUpdate z j c ∈ evenTContribSet p κ d T := by
  classical simp [evenSubtractedSet]

private noncomputable def evenGoodFibersSet {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) :
    Finset (Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) := by
  classical
  exact univ.filter fun z ↦
    z ∈ evenActiveSourceSet p κ d T ∧
      fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j ∧
      ∀ c : ZMod (m j.1), ¬ IsTContributingEven p κ d (restrictionOfCompl T (coordUpdate z j c))

private lemma mem_evenGoodFibersSet_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι)
    (j : ↥(Tᶜ : Finset ι)) (z : Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1)) :
    z ∈ evenGoodFibersSet p κ d T j ↔
      z ∈ evenActiveSourceSet p κ d T ∧
        fiberOutCoord (maxSide m) (projPMF Tᶜ p) κ z j ∧
        ∀ c : ZMod (m j.1),
          ¬ IsTContributingEven p κ d (restrictionOfCompl T (coordUpdate z j c)) := by
  classical simp [evenGoodFibersSet]

private lemma expectPMF_uniformSeqPMF_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    (htn : t < Fintype.card ι) (i : Fin (t + 1)) (f : Finset ι → ι → ℝ) :
    expectPMF (uniformSeqPMF (t + 1) htn) (fun π ↦ f (seqSet (punctureSeq π i)) (π i)) =
      expectPMF (uniformSubsetPMF t htn.le)
        (fun T ↦ ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, f T x) := by
  classical
  let S := {p : CoordSeq t ι × ι // p.2 ∉ seqSet p.1}
  let eFun : CoordSeq (t + 1) ι → S := fun π ↦
    ⟨(punctureSeq π i, π i), Finset.mem_compl.mp (mem_compl_seqSet_punctureSeq π i)⟩
  have heInj : Function.Injective eFun := by
    intro π₁ π₂ heq
    have h1 : punctureSeq π₁ i = punctureSeq π₂ i := congrArg (fun q ↦ q.1.1) heq
    have h2 : π₁ i = π₂ i := congrArg (fun q ↦ q.1.2) heq
    ext k
    by_cases hk : k = i
    · subst hk; exact h2
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hk
      simpa [punctureSeq_apply] using DFunLike.congr_fun h1 j
  have hcard_S : Fintype.card S = (Fintype.card ι).descFactorial (t + 1) := by
    rw [Fintype.card_of_subtype (univ.filter fun p : CoordSeq t ι × ι ↦ p.2 ∉ seqSet p.1)
      (fun _ ↦ Finset.mem_filter_univ _), Finset.card_filter, Fintype.sum_prod_type]
    simp_rw [← Finset.card_filter]
    have hrow (τ : CoordSeq t ι) :
        (univ.filter fun x : ι ↦ x ∉ seqSet τ).card = Fintype.card ι - t := by
      have heq : (univ.filter fun x : ι ↦ x ∉ seqSet τ) = (seqSet τ)ᶜ := by ext x; simp
      rw [heq, Finset.card_compl, card_seqSet]
    simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, card_coordSeq]
    rw [Nat.descFactorial_succ, mul_comm]
  let e : CoordSeq (t + 1) ι ≃ S := Equiv.ofBijective eFun
    ((Fintype.bijective_iff_injective_and_card eFun).mpr ⟨heInj, by rw [hcard_S, card_coordSeq]⟩)
  have hsum_π : ∑ π : CoordSeq (t + 1) ι, f (seqSet (punctureSeq π i)) (π i) =
      ∑ τ : CoordSeq t ι, ∑ x ∈ (seqSet τ)ᶜ, f (seqSet τ) x := by
    calc ∑ π : CoordSeq (t + 1) ι, f (seqSet (punctureSeq π i)) (π i)
        = ∑ s : S, f (seqSet s.1.1) s.1.2 := Equiv.sum_comp e (fun s : S ↦ f (seqSet s.1.1) s.1.2)
      _ = ∑ p ∈ univ.filter (fun p : CoordSeq t ι × ι ↦ p.2 ∉ seqSet p.1),
            f (seqSet p.1) p.2 := by
          refine Finset.sum_bij (fun s _ ↦ s.1)
            (fun s _ ↦ Finset.mem_filter.mpr ⟨mem_univ _, s.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun p hp ↦ ⟨⟨p, (Finset.mem_filter.mp hp).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
      _ = ∑ τ : CoordSeq t ι, ∑ x : ι, if x ∉ seqSet τ then f (seqSet τ) x else 0 := by
          rw [Finset.sum_filter, Fintype.sum_prod_type]
      _ = ∑ τ : CoordSeq t ι, ∑ x ∈ (seqSet τ)ᶜ, f (seqSet τ) x := by
          refine Finset.sum_congr rfl fun τ _ ↦ ?_
          rw [← Finset.sum_filter]
          exact Finset.sum_congr (by ext x; simp) fun _ _ ↦ rfl
  rw [expectPMF_def]
  simp_rw [toProbDist_uniformSeqPMF htn]
  rw [← Finset.mul_sum, hsum_π, Nat.descFactorial_succ, Nat.cast_mul, mul_inv, mul_comm
    (((Fintype.card ι - t : ℕ) : ℝ)⁻¹), mul_assoc]
  have hinner : ((Fintype.card ι).descFactorial t : ℝ)⁻¹ *
        (((Fintype.card ι - t : ℕ) : ℝ)⁻¹ *
          ∑ τ : CoordSeq t ι, ∑ x ∈ (seqSet τ)ᶜ, f (seqSet τ) x) =
      expectPMF (uniformSeqPMF t htn.le)
        (fun τ ↦ ((Fintype.card ι - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ (seqSet τ)ᶜ, f (seqSet τ) x) := by
    rw [expectPMF_def]
    simp_rw [toProbDist_uniformSeqPMF htn.le, ← Finset.mul_sum]
  rw [hinner]; symm; rw [← map_seqSet_uniformSeqPMF htn.le, expectPMF_map]

private lemma sum_coordUpdate_eq {ι_K : Type*} [Fintype ι_K] [DecidableEq ι_K] {K : ι_K → ℕ}
    [∀ i, NeZero (K i)] (j : ι_K) (F : Hypergrid K → ZMod (K j) → ℝ) :
    ∑ c : ZMod (K j), ∑ z : Hypergrid K, F z c =
      ∑ w : Hypergrid K, ∑ a : ZMod (K j), F (coordUpdate w j a) (w j) := by
  let ψ : ZMod (K j) × Hypergrid K ≃ ZMod (K j) × Hypergrid K :=
    ⟨fun q ↦ (q.2 j, coordUpdate q.2 j q.1), fun q ↦ (q.2 j, coordUpdate q.2 j q.1),
      fun ⟨a, w⟩ ↦ Prod.ext (coordUpdate_same w j a)
        (by dsimp only; rw [coordUpdate_idem, coordUpdate_eq_self]),
      fun ⟨a, w⟩ ↦ Prod.ext (coordUpdate_same w j a)
        (by dsimp only; rw [coordUpdate_idem, coordUpdate_eq_self])⟩
  calc ∑ c : ZMod (K j), ∑ z : Hypergrid K, F z c
      = ∑ q : ZMod (K j) × Hypergrid K, F q.2 q.1 := by
        symm; exact Fintype.sum_prod_type (fun q : ZMod (K j) × Hypergrid K ↦ F q.2 q.1)
    _ = ∑ q : ZMod (K j) × Hypergrid K, F (coordUpdate q.2 j q.1) (q.2 j) :=
        Fintype.sum_equiv ψ (fun q ↦ F q.2 q.1)
          (fun q ↦ F (coordUpdate q.2 j q.1) (q.2 j)) fun _ ↦ by
          dsimp only [ψ, Equiv.coe_fn_mk]
          rw [coordUpdate_idem, coordUpdate_eq_self, coordUpdate_same]
    _ = ∑ w : Hypergrid K, ∑ a : ZMod (K j), F (coordUpdate w j a) (w j) := by
        rw [Fintype.sum_prod_type (fun q : ZMod (K j) × Hypergrid K ↦
          F (coordUpdate q.2 j q.1) (q.2 j)), Finset.sum_comm]

private lemma subtracted_prob_le_of_fiberPeel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {m : ι → ℕ} [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (T : Finset ι) :
    ∑ j : ↥(Tᶜ : Finset ι), probEvent (projPMF Tᶜ p) (evenSubtractedSet p κ d T j) ≤
      2 * (d : ℝ) * ((maxSide m : ℝ) + 1) *
        probEvent (projPMF Tᶜ p) (evenTContribSet p κ d T) := by
  classical
  let ℓ := projPMF Tᶜ p
  let A_T := evenActiveSourceSet p κ d T
  let B_T := evenTContribSet p κ d T
  let F (j : ↥(Tᶜ : Finset ι)) (z : Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1))
      (c : ZMod (m j.1)) : ℝ :=
    if z ∈ A_T ∧ fiberOutCoord (maxSide m) ℓ κ z j ∧ coordUpdate z j c ∈ B_T then
      ℓ.toProbDist z else 0
  have hstep (j : ↥(Tᶜ : Finset ι)) :
      probEvent ℓ (evenSubtractedSet p κ d T j) ≤
        ((maxSide m : ℝ) + 1) * ∑ w ∈ B_T, ℓ.toProbDist w *
          ((univ.filter fun a : ZMod (m j.1) ↦
            coordUpdate w j a ∈ A_T ∧
              fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j).card : ℝ) := by
    have h1 : probEvent ℓ (evenSubtractedSet p κ d T j) ≤
        ∑ c : ZMod (m j.1), ∑ z, F j z c := by
      rw [probEvent_def, Finset.sum_comm]
      calc ∑ z ∈ evenSubtractedSet p κ d T j, ℓ.toProbDist z
          ≤ ∑ z ∈ evenSubtractedSet p κ d T j, ∑ c : ZMod (m j.1), F j z c := by
            refine Finset.sum_le_sum fun z hz ↦ ?_
            obtain ⟨hzA, hzOut, c₀, hc₀⟩ := (mem_evenSubtractedSet_iff p κ d T j z).mp hz
            have hF : F j z c₀ = ℓ.toProbDist z := by
              dsimp only [F, A_T, B_T, ℓ]
              exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hzA, hzOut, hc₀⟩ h
            rw [← hF]
            exact Finset.single_le_sum (f := F j z) (fun c _ ↦ by
              dsimp only [F]; split_ifs <;> [exact ℓ.toProbDist_nonneg z; exact le_rfl])
              (mem_univ c₀)
        _ ≤ ∑ z : Hypergrid (fun r : (Tᶜ : Finset ι) ↦ m r.1), ∑ c : ZMod (m j.1), F j z c :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun z _ _ ↦
              Finset.sum_nonneg fun c _ ↦ by
                dsimp only [F]; split_ifs <;> [exact ℓ.toProbDist_nonneg z; exact le_rfl]
    have h2 : ∑ c : ZMod (m j.1), ∑ z, F j z c =
        ∑ w, ∑ a : ZMod (m j.1), F j (coordUpdate w j a) (w j) :=
      sum_coordUpdate_eq j (F j)
    have h3 : ∑ w, ∑ a : ZMod (m j.1), F j (coordUpdate w j a) (w j) ≤
        ((maxSide m : ℝ) + 1) * ∑ w ∈ B_T, ℓ.toProbDist w *
          ((univ.filter fun a : ZMod (m j.1) ↦
            coordUpdate w j a ∈ A_T ∧
              fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.univ_inter B_T, ← Finset.filter_mem_eq_inter,
        Finset.sum_filter]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      by_cases hw : w ∈ B_T
      · simp only [hw, ↓reduceIte]
        calc ∑ a : ZMod (m j.1), F j (coordUpdate w j a) (w j)
            ≤ ∑ a : ZMod (m j.1), (if coordUpdate w j a ∈ A_T ∧
                fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j then
                  ((maxSide m : ℝ) + 1) * ℓ.toProbDist w else 0) := by
              refine Finset.sum_le_sum fun a _ ↦ ?_
              dsimp only [F]
              rw [coordUpdate_idem, coordUpdate_eq_self]
              by_cases hcond : coordUpdate w j a ∈ A_T ∧
                  fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j
              · simp only [hcond, hw, and_self, ↓reduceIte]
                have hratio := prob_le_mul_of_isCleanScaleFiber
                  (fiberOutCoord_iff.mp hcond.2).1 (w j)
                rwa [coordUpdate_idem, coordUpdate_eq_self] at hratio
              · have hnot : ¬ (coordUpdate w j a ∈ A_T ∧
                    fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j ∧ w ∈ B_T) :=
                  fun h ↦ hcond ⟨h.1, h.2.1⟩
                simp only [hcond, hnot, ↓reduceIte, le_rfl]
          _ = ((maxSide m : ℝ) + 1) * (ℓ.toProbDist w *
                ((univ.filter fun a : ZMod (m j.1) ↦
                  coordUpdate w j a ∈ A_T ∧
                    fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j).card : ℝ)) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      · simp only [hw, ↓reduceIte]
        refine le_of_eq (Finset.sum_eq_zero fun a _ ↦ ?_)
        dsimp only [F]; simp [coordUpdate_idem, coordUpdate_eq_self, hw]
    exact h1.trans (h2.trans_le h3)
  calc ∑ j : ↥(Tᶜ : Finset ι), probEvent ℓ (evenSubtractedSet p κ d T j)
      ≤ ∑ j : ↥(Tᶜ : Finset ι), ((maxSide m : ℝ) + 1) * ∑ w ∈ B_T, ℓ.toProbDist w *
          ((univ.filter fun a : ZMod (m j.1) ↦
            coordUpdate w j a ∈ A_T ∧
              fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j).card : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hstep j
    _ = ((maxSide m : ℝ) + 1) * ∑ w ∈ B_T, ℓ.toProbDist w *
          ∑ j : ↥(Tᶜ : Finset ι), ((univ.filter fun a : ZMod (m j.1) ↦
            coordUpdate w j a ∈ A_T ∧
              fiberOutCoord (maxSide m) ℓ κ (coordUpdate w j a) j).card : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by rw [← Finset.mul_sum])
    _ ≤ ((maxSide m : ℝ) + 1) * ∑ w ∈ B_T, ℓ.toProbDist w * (2 * (d : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun w hw ↦
          mul_le_mul_of_nonneg_left ?_ (ℓ.toProbDist_nonneg w)) (by positivity)
        have hw_notA : w ∉ A_T := fun hA ↦
          ((mem_evenActiveSourceSet_iff p κ d T w).mp hA).2.2
            ((mem_evenTContribSet_iff p κ d T w).mp hw)
        have hdeg : ∀ u ∈ A_T, fiberOutDeg (maxSide m) ℓ κ u ≤ 2 * d := fun u hu ↦
          ((mem_evenActiveSourceSet_iff p κ d T u).mp hu).2.1
        exact_mod_cast fiber_lemma3_4 (maxSide m) ℓ κ A_T hw_notA hdeg
    _ = 2 * (d : ℝ) * ((maxSide m : ℝ) + 1) * probEvent ℓ B_T := by
        rw [probEvent_def, ← Finset.sum_mul]; ring

private lemma evenGoodFibers_sum_lb {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (p : PMF (Hypergrid m)) (κ d : ℕ) (ξ : ℝ) (T : Finset ι)
    (hdeg : ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
      d ≤ fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ x ∧
      fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ x ≤ 2 * d)) :
    (d : ℝ) * ξ - (d : ℝ) * (2 * (maxSide m : ℝ) + 3) *
        probEvent (projPMF Tᶜ p) (evenTContribSet p κ d T) ≤
      ∑ j : ↥(Tᶜ : Finset ι), probEvent (projPMF Tᶜ p) (evenGoodFibersSet p κ d T j) := by
  classical
  let ℓ := projPMF Tᶜ p
  let A_T := evenActiveSourceSet p κ d T
  let B_T := evenTContribSet p κ d T
  have hdiff (j : ↥(Tᶜ : Finset ι)) :
      probEvent ℓ (evenFirstSet p κ d T j) - probEvent ℓ (evenSubtractedSet p κ d T j) ≤
        probEvent ℓ (evenGoodFibersSet p κ d T j) := by
    rw [probEvent_eq_expectPMF, probEvent_eq_expectPMF, probEvent_eq_expectPMF, ← expectPMF_sub]
    refine expectPMF_mono ℓ fun z ↦ ?_
    by_cases hz1 : z ∈ evenFirstSet p κ d T j
    · obtain ⟨hzA, hzOut⟩ := (mem_evenFirstSet_iff p κ d T j z).mp hz1
      by_cases hz2 : z ∈ evenSubtractedSet p κ d T j
      · simp only [hz1, hz2, ↓reduceIte, sub_self]
        split_ifs <;> norm_num
      · have hnot : ∀ c : ZMod (m j.1),
            ¬ IsTContributingEven p κ d (restrictionOfCompl T (coordUpdate z j c)) := by
          intro c hc
          exact hz2 ((mem_evenSubtractedSet_iff p κ d T j z).mpr
            ⟨hzA, hzOut, c, (mem_evenTContribSet_iff p κ d T _).mpr hc⟩)
        have hzG : z ∈ evenGoodFibersSet p κ d T j :=
          (mem_evenGoodFibersSet_iff p κ d T j z).mpr ⟨hzA, hzOut, hnot⟩
        simp [hz1, hz2, hzG]
    · have hz2 : z ∉ evenSubtractedSet p κ d T j := fun h ↦
        let ⟨hzA, hzOut, _⟩ := (mem_evenSubtractedSet_iff p κ d T j z).mp h
        hz1 ((mem_evenFirstSet_iff p κ d T j z).mpr ⟨hzA, hzOut⟩)
      simp only [hz1, hz2, ↓reduceIte, sub_zero]
      split_ifs <;> norm_num
  have hsub_sum := Finset.sum_le_sum fun j (_ : j ∈ univ) ↦ hdiff j
  rw [Finset.sum_sub_distrib] at hsub_sum
  have hpos_sum :
      (d : ℝ) * (ξ - probEvent ℓ B_T) ≤
        ∑ j : ↥(Tᶜ : Finset ι), probEvent ℓ (evenFirstSet p κ d T j) := by
    have hswap :
        ∑ j : ↥(Tᶜ : Finset ι), probEvent ℓ (evenFirstSet p κ d T j) =
          expectPMF ℓ (fun z ↦ if z ∈ A_T then (fiberOutDeg (maxSide m) ℓ κ z : ℝ) else 0) := by
      simp_rw [probEvent_eq_expectPMF, expectPMF_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← Finset.mul_sum]
      congr 1
      by_cases hz : z ∈ A_T
      · simp_rw [mem_evenFirstSet_iff]
        have hz' : z ∈ evenActiveSourceSet p κ d T := hz
        simp only [hz', true_and, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          ite_eq_left_iff.mpr (fun h ↦ absurd hz h)]
        rw [fiberOutDeg_eq_card]
      · simp_rw [mem_evenFirstSet_iff]
        have hz' : z ∉ evenActiveSourceSet p κ d T := hz
        simp [hz, hz']
    rw [hswap]
    have hA_lb : (d : ℝ) * probEvent ℓ A_T ≤
        expectPMF ℓ (fun z ↦ if z ∈ A_T then (fiberOutDeg (maxSide m) ℓ κ z : ℝ) else 0) := by
      rw [probEvent_eq_expectPMF, ← expectPMF_const_mul]
      refine expectPMF_mono ℓ fun z ↦ ?_
      by_cases hz : z ∈ A_T
      · simp only [hz, ↓reduceIte, mul_one]
        exact_mod_cast ((mem_evenActiveSourceSet_iff p κ d T z).mp hz).1
      · simp [hz]
    have hD_sub : ξ ≤ probEvent ℓ A_T + probEvent ℓ B_T := by
      refine hdeg.trans (probEvent_le_add_of_subset ℓ fun x hx ↦ ?_)
      have hx_deg := (Finset.mem_filter.mp hx).2
      by_cases hxB : x ∈ B_T
      · exact Or.inr hxB
      · exact Or.inl ((mem_evenActiveSourceSet_iff p κ d T x).mpr
          ⟨hx_deg.1, hx_deg.2, fun htc ↦ hxB ((mem_evenTContribSet_iff p κ d T x).mpr htc)⟩)
    exact (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg d)).trans hA_lb
  have hneg_sum := subtracted_prob_le_of_fiberPeel p κ d T
  have hcomb := sub_le_sub hpos_sum hneg_sum
  refine le_trans (le_of_eq (by ring)) (hcomb.trans hsub_sum)

private lemma active_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] {t : ℕ} (p : PMF (Hypergrid m)) (π : CoordSeq (t + 1) ι)
    (y : Hypergrid m) (κ d : ℕ) (hd1 : 1 ≤ d) (S : Finset (Fin (t + 1)))
    (hclean : ∀ i ∈ S, ∃ hi : π i ∈ (seqSet (punctureSeq π i))ᶜ,
      isCleanScaleFiber (maxSide m) (projPMF (seqSet (punctureSeq π i))ᶜ p) κ
        ⟨π i, hi⟩ (fun j : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y j.1))
    (hnot : ∀ i ∈ S, ∀ a : ZMod (m (π i)),
      ¬ IsTContributingEven p κ d (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a))) :
    (S.card : ℝ) / (16 * √(d : ℝ) * (maxSide m : ℝ) ^ κ) ≤
      restrictedBiasNorm p (seqRestriction π y) := by
  have hm_real : (2 : ℝ) ≤ maxSide m := by exact_mod_cast two_le_maxSide m
  have hm_pos : (0 : ℝ) < maxSide m := by linarith
  have hcap := cap_of_not_tContributing p π y κ d S hclean hnot
  have hceil : ⌈32 * (d : ℝ) / (maxSide m : ℝ)⌉₊ ≤ 16 * d := by
    rw [Nat.ceil_le]; push_cast
    calc 32 * (d : ℝ) / (maxSide m : ℝ)
        ≤ 32 * (d : ℝ) / 2 := div_le_div_of_nonneg_left (by positivity) (by norm_num) hm_real
      _ = 16 * (d : ℝ) := by ring
  have hS_le : (S.card : ℝ) ≤ 16 * (d : ℝ) := by
    exact_mod_cast hcap.trans (max_le (by omega) hceil)
  have hlb := biasNormSq_ge_card_div_of_clean p π y κ S hclean
  have hsqrt : √(S.card : ℝ) / (4 * (maxSide m : ℝ) ^ κ) ≤
      restrictedBiasNorm p (seqRestriction π y) := by
    rw [restrictedBiasNorm_def, biasNorm_def]
    have hsq_eq : (4 * (maxSide m : ℝ) ^ κ) ^ 2 = 16 * (maxSide m : ℝ) ^ (2 * κ) := by
      rw [mul_pow, ← pow_mul, mul_comm κ 2]; norm_num
    rw [← hsq_eq] at hlb
    calc √(S.card : ℝ) / (4 * (maxSide m : ℝ) ^ κ)
        = √((S.card : ℝ) / (4 * (maxSide m : ℝ) ^ κ) ^ 2) := by
          rw [Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
      _ ≤ √(biasNormSq (condPMF p (seqRestriction π y))) := Real.sqrt_le_sqrt hlb
  have h16 : √(16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrt_le : √(S.card : ℝ) ≤ 4 * √(d : ℝ) := by
    have h1 := Real.sqrt_le_sqrt hS_le
    rwa [Real.sqrt_mul (by norm_num), h16] at h1
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  calc (S.card : ℝ) / (16 * √(d : ℝ) * (maxSide m : ℝ) ^ κ)
      = (√(S.card : ℝ) * √(S.card : ℝ)) / (16 * √(d : ℝ) * (maxSide m : ℝ) ^ κ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ ≤ (√(S.card : ℝ) * (4 * √(d : ℝ))) / (16 * √(d : ℝ) * (maxSide m : ℝ) ^ κ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le (Real.sqrt_nonneg _))
          (by positivity)
    _ = √(S.card : ℝ) / (4 * (maxSide m : ℝ) ^ κ) := by
        field_simp [hd_pos.ne', (pow_pos hm_pos κ).ne']; norm_num
    _ ≤ restrictedBiasNorm p (seqRestriction π y) := hsqrt

/-- Case 2 (even edges) bias lower bound (`main.tex:1266-1391`, repaired via hypergraph
fiber-peeling): given a dense family `E'` of `t`-subsets whose `Tᶜ`-marginals concentrate on
vertices of fiber outdegree in `[d, 2d]` at scale `κ` satisfying the bucketing bound `hprod`,
the sum of expected `t`- and `(t + 1)`-restricted bias norms is at least
`α / (2^36 * m_max^5 * L_nmα^7) * (t / n)`. -/
theorem lemma3_1_case2 {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ι → ℕ}
    [∀ i, NeZero (m i)] (hm : ValidSideLengths m) {t : ℕ} (ht1 : 1 ≤ t)
    (htn : t < Fintype.card ι) (p : PMF (Hypergrid m))
    (hα : 0 < expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)))
    (κ d : ℕ) (ζ' ξ : ℝ) (E' : Finset (Finset ι))
    (_hκ1 : 1 ≤ κ) (hd1 : 1 ≤ d) (hζ' : 0 < ζ') (hξ : 0 < ξ)
    (hE'_card : ∀ T ∈ E', T.card = t)
    (hE'_prob : ζ' ≤ probEvent (uniformSubsetPMF t htn.le) E')
    (hE'_deg : ∀ T ∈ E', ξ ≤ probEvent (projPMF Tᶜ p) (univ.filter fun x ↦
      d ≤ fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ x ∧
      fiberOutDeg (maxSide m) (projPMF Tᶜ p) κ x ≤ 2 * d))
    (hprod : (maxSide m : ℝ) ^ κ *
        expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p)) /
        ((2 ^ 30 : ℝ) * (maxSide m : ℝ) ^ 3 *
          (Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) /
            expectPMF (uniformSubsetPMF t htn.le)
              (fun T ↦ tvDistUniform (projPMF Tᶜ p))) + 1) ^ 7) ≤
        ζ' * √(d : ℝ) * ξ) :
    let α := expectPMF (uniformSubsetPMF t htn.le) (fun T ↦ tvDistUniform (projPMF Tᶜ p))
    let L_nmα := Real.log ((Fintype.card ι : ℝ) * (maxSide m : ℝ) / α) + 1
    α / ((2 ^ 36 : ℝ) * (maxSide m : ℝ) ^ 5 * L_nmα ^ 7) *
        ((t : ℝ) / (Fintype.card ι : ℝ)) ≤
      expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) +
        expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
  classical
  intro α L_nmα
  let n := Fintype.card ι
  let m_max := maxSide m
  change (m_max : ℝ) ^ κ * α / ((2 ^ 30 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
    ζ' * √(d : ℝ) * ξ at hprod
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < n)
  have hm_real : (2 : ℝ) ≤ (m_max : ℝ) := by
    exact_mod_cast (hm.two_le i₀).trans (le_maxSide m i₀)
  have hm_pos : (0 : ℝ) < (m_max : ℝ) := by linarith
  have hα_pos : 0 < α := hα
  have hα_le1 : α ≤ 1 := expectPMF_le_of_le _ fun _ ↦ tvDistUniform_le_one _
  have hL_ge1 : 1 ≤ L_nmα := by
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 ≤ n)
    have hX : (1 : ℝ) ≤ (n : ℝ) * (m_max : ℝ) / α := by
      rw [le_div_iff₀ hα_pos]; nlinarith
    have hlog := Real.log_nonneg hX
    change 1 ≤ Real.log ((n : ℝ) * (m_max : ℝ) / α) + 1
    linarith
  have hL_pos : 0 < L_nmα := by linarith
  have hd_pos : (0 : ℝ) < √(d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  let μT := uniformSubsetPMF t htn.le
  let B_T := fun T ↦ evenTContribSet p κ d T
  let P_t : ℝ := expectPMF μT (fun T ↦ probEvent (projPMF Tᶜ p) (B_T T))
  have hPt_nn : 0 ≤ P_t := expectPMF_nonneg _ fun _ ↦ probEvent_nonneg _ _
  have hPt_le : (√(d : ℝ) / (m_max : ℝ) ^ (κ + 1)) * P_t ≤
      expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) := by
    rw [fixedSizeRestrictionPMF_def, expectPMF_bind]
    simp_rw [expectPMF_map, ← expectPMF_projPMF_restrictionOfCompl p _ (restrictedBiasNorm p)]
    dsimp only [P_t]
    rw [← expectPMF_const_mul]
    refine expectPMF_mono _ fun T ↦ ?_
    rw [probEvent_eq_expectPMF, ← expectPMF_const_mul]
    refine expectPMF_mono _ fun w ↦ ?_
    by_cases hw : w ∈ B_T T
    · have htc := (mem_evenTContribSet_iff p κ d T w).mp hw
      rw [isTContributingEven_iff] at htc
      simpa [hw] using htc
    · simp only [hw, ↓reduceIte, mul_zero, restrictedBiasNorm_def]
      exact biasNorm_nonneg _
  have hnonneg_t : 0 ≤ expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) :=
    expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
  have hnonneg_t1 :
      0 ≤ expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) :=
    expectPMF_nonneg _ fun _ ↦ by rw [restrictedBiasNorm_def]; exact biasNorm_nonneg _
  have htn_le1 : (t : ℝ) / (n : ℝ) ≤ 1 := by
    rw [div_le_one hn_pos]; exact_mod_cast htn.le
  by_cases hcase2A : ζ' * ξ / (8 * (m_max : ℝ)) ≤ P_t
  · have hstep_2A : α / ((2 ^ 33 : ℝ) * (m_max : ℝ) ^ 5 * L_nmα ^ 7) ≤
        expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) := by
      have h1 : (√(d : ℝ) / (m_max : ℝ) ^ (κ + 1)) * (ζ' * ξ / (8 * (m_max : ℝ))) ≤
          (√(d : ℝ) / (m_max : ℝ) ^ (κ + 1)) * P_t :=
        mul_le_mul_of_nonneg_left hcase2A (by positivity)
      have h2 : (ζ' * √(d : ℝ) * ξ) / (8 * (m_max : ℝ) ^ (κ + 2)) ≤
          expectPMF (fixedSizeRestrictionPMF t htn.le p) (restrictedBiasNorm p) := by
        refine le_trans (le_of_eq ?_) (h1.trans hPt_le)
        rw [pow_succ' _ (κ + 1)]; ring
      have h3 : α / ((2 ^ 33 : ℝ) * (m_max : ℝ) ^ 5 * L_nmα ^ 7) ≤
          (ζ' * √(d : ℝ) * ξ) / (8 * (m_max : ℝ) ^ (κ + 2)) := by
        have hdiv := div_le_div_of_nonneg_right hprod
          (by positivity : (0 : ℝ) ≤ 8 * (m_max : ℝ) ^ (κ + 2))
        refine le_trans (le_of_eq ?_) hdiv
        rw [show (m_max : ℝ) ^ (κ + 2) = (m_max : ℝ) ^ κ * (m_max : ℝ) ^ 2 by rw [pow_add]]
        field_simp [hm_pos.ne', hL_pos.ne']
        ring
      exact h3.trans h2
    have hlow_2A : α / ((2 ^ 36 : ℝ) * (m_max : ℝ) ^ 5 * L_nmα ^ 7) * ((t : ℝ) / (n : ℝ)) ≤
        α / ((2 ^ 33 : ℝ) * (m_max : ℝ) ^ 5 * L_nmα ^ 7) :=
      (mul_le_of_le_one_right (by positivity) htn_le1).trans
        (div_le_div_of_nonneg_left hα_pos.le (by positivity) (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) (by positivity)))
    exact (hlow_2A.trans hstep_2A).trans (le_add_of_nonneg_right hnonneg_t1)
  · push Not at hcase2A
    let g (T : Finset ι) (x : ι) : ℝ :=
      if hx : x ∈ Tᶜ then probEvent (projPMF Tᶜ p) (evenGoodFibersSet p κ d T ⟨x, hx⟩)
      else 0
    have hg_nn (T : Finset ι) (x : ι) : 0 ≤ g T x := by
      dsimp only [g]; split_ifs
      · exact probEvent_nonneg _ _
      · exact le_rfl
    have hT_lb (T : Finset ι) (hT : T ∈ E') :
        ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ξ -
            (d : ℝ) * (2 * (m_max : ℝ) + 3) * probEvent (projPMF Tᶜ p) (B_T T)) ≤
          ((n - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, g T x := by
      have hTc : Tᶜ.card = n - t := by rw [Finset.card_compl, hE'_card T hT]
      have hcoe : ∑ x ∈ Tᶜ, g T x =
          ∑ j : ↥(Tᶜ : Finset ι), probEvent (projPMF Tᶜ p) (evenGoodFibersSet p κ d T j) := by
        rw [← Finset.sum_coe_sort Tᶜ]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g]; split_ifs with hj
        · rfl
        · exact absurd j.2 hj
      rw [← hTc, hcoe]
      exact mul_le_mul_of_nonneg_left (evenGoodFibers_sum_lb p κ d ξ T (hE'_deg T hT))
        (by positivity)
    have hE_expect : ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ζ' * ξ -
          (d : ℝ) * (2 * (m_max : ℝ) + 3) * P_t) ≤
        expectPMF μT (fun T ↦ ((n - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, g T x) := by
      have hsub_sum :
          ∑ T ∈ E', μT.toProbDist T * (((n - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, g T x) ≤
            expectPMF μT (fun T ↦ ((n - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, g T x) := by
        rw [expectPMF_def]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E') fun T _ _ ↦
          mul_nonneg (μT.toProbDist_nonneg T)
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦ hg_nn T x))
      refine le_trans ?_ hsub_sum
      calc ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ζ' * ξ - (d : ℝ) * (2 * (m_max : ℝ) + 3) * P_t)
          ≤ ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * probEvent μT E' * ξ -
              (d : ℝ) * (2 * (m_max : ℝ) + 3) *
                ∑ T ∈ E', μT.toProbDist T * probEvent (projPMF Tᶜ p) (B_T T)) := by
            refine mul_le_mul_of_nonneg_left (sub_le_sub ?_ ?_) (by positivity)
            · calc (d : ℝ) * ζ' * ξ = (d : ℝ) * ξ * ζ' := by ring
                _ ≤ (d : ℝ) * ξ * probEvent μT E' :=
                    mul_le_mul_of_nonneg_left hE'_prob (by positivity)
                _ = (d : ℝ) * probEvent μT E' * ξ := by ring
            · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              dsimp only [P_t]; rw [expectPMF_def]
              exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E') fun T _ _ ↦
                mul_nonneg (μT.toProbDist_nonneg T) (probEvent_nonneg _ _)
        _ = ∑ T ∈ E', μT.toProbDist T * (((n - t : ℕ) : ℝ)⁻¹ *
              ((d : ℝ) * ξ - (d : ℝ) * (2 * (m_max : ℝ) + 3) *
                probEvent (projPMF Tᶜ p) (B_T T))) := by
            rw [probEvent_def, mul_sub]
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            congr 1
            · simp only [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            · simp only [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ T ∈ E', μT.toProbDist T * (((n - t : ℕ) : ℝ)⁻¹ * ∑ x ∈ Tᶜ, g T x) :=
            Finset.sum_le_sum fun T hT ↦
              mul_le_mul_of_nonneg_left (hT_lb T hT) (μT.toProbDist_nonneg T)
    let S_act (π : CoordSeq (t + 1) ι) (y : Hypergrid m) : Finset (Fin (t + 1)) :=
      univ.filter fun i : Fin (t + 1) ↦
        (∃ hi : π i ∈ (seqSet (punctureSeq π i))ᶜ,
          isCleanScaleFiber m_max (projPMF (seqSet (punctureSeq π i))ᶜ p) κ ⟨π i, hi⟩
            (fun j : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y j.1)) ∧
        (∀ a : ZMod (m (π i)), ¬ IsTContributingEven p κ d
          (seqRestriction (punctureSeq π i) (coordUpdate y (π i) a)))
    have hi_le (i : Fin (t + 1)) :
        expectPMF (uniformSeqPMF (t + 1) htn) (fun π ↦ g (seqSet (punctureSeq π i)) (π i)) ≤
          expectPMF (seqRestrictionPMF (t + 1) htn p)
            (fun q ↦ if i ∈ S_act q.1 q.2 then (1 : ℝ) else 0) := by
      rw [seqRestrictionPMF_def, expectPMF_bind]
      simp_rw [expectPMF_map]
      refine expectPMF_mono _ fun π ↦ ?_
      have hi := mem_compl_seqSet_punctureSeq π i
      dsimp only [g]
      split_ifs
      rw [probEvent_eq_expectPMF, projPMF_def, expectPMF_map]
      refine expectPMF_mono p fun y ↦ ?_
      by_cases hy : (fun r : ((seqSet (punctureSeq π i))ᶜ : Finset ι) ↦ y r.1) ∈
          evenGoodFibersSet p κ d (seqSet (punctureSeq π i)) ⟨π i, hi⟩
      · have hmem := (mem_evenGoodFibersSet_iff p κ d _ _ _).mp hy
        have hact : i ∈ S_act π y := by
          rw [Finset.mem_filter]
          refine ⟨mem_univ i, ⟨hi, (fiberOutCoord_iff.mp hmem.2.1).1⟩, fun a ↦ ?_⟩
          have ha := hmem.2.2 a
          rwa [restrictionOfCompl_punctureSeq_coordUpdate π y i hi a] at ha
        simp [hy, hact]
      · simp only [hy, ↓reduceIte]
        split_ifs <;> norm_num
    have hcard_exp_lb :
        ((t + 1 : ℕ) : ℝ) * (((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ζ' * ξ -
            (d : ℝ) * (2 * (m_max : ℝ) + 3) * P_t)) ≤
          expectPMF (seqRestrictionPMF (t + 1) htn p) (fun q ↦ ((S_act q.1 q.2).card : ℝ)) := by
      have hper_i (i : Fin (t + 1)) :
          ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ζ' * ξ -
              (d : ℝ) * (2 * (m_max : ℝ) + 3) * P_t) ≤
            expectPMF (seqRestrictionPMF (t + 1) htn p)
              (fun q ↦ if i ∈ S_act q.1 q.2 then (1 : ℝ) else 0) :=
        hE_expect.trans ((expectPMF_uniformSeqPMF_succ htn i g).symm.trans_le (hi_le i))
      have hsum_i := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (t + 1)))) ↦ hper_i i
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_i
      refine hsum_i.trans_eq ?_
      simp_rw [expectPMF_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.filter_mem_eq_inter, Finset.univ_inter]
    have h2m3 : (2 * (m_max : ℝ) + 3) * P_t ≤ (ζ' * ξ) / 2 :=
      (mul_le_mul (by linarith : 2 * (m_max : ℝ) + 3 ≤ 4 * (m_max : ℝ)) hcase2A.le
        hPt_nn (by positivity)).trans_eq (by field_simp [hm_pos.ne']; ring)
    have hcard_clean :
        ((t + 1 : ℕ) : ℝ) * ((d : ℝ) * ζ' * ξ / (2 * ((n - t : ℕ) : ℝ))) ≤
          expectPMF (seqRestrictionPMF (t + 1) htn p) (fun q ↦ ((S_act q.1 q.2).card : ℝ)) := by
      have hdiff_lb : (d : ℝ) * ζ' * ξ / 2 ≤
          (d : ℝ) * ζ' * ξ - (d : ℝ) * (2 * (m_max : ℝ) + 3) * P_t := by
        linarith [mul_le_mul_of_nonneg_left h2m3 (Nat.cast_nonneg d)]
      refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hcard_exp_lb
      rw [show (d : ℝ) * ζ' * ξ / (2 * ((n - t : ℕ) : ℝ)) =
          ((n - t : ℕ) : ℝ)⁻¹ * ((d : ℝ) * ζ' * ξ / 2) by ring]
      exact mul_le_mul_of_nonneg_left hdiff_lb (by positivity)
    have hbias_lb :
        expectPMF (seqRestrictionPMF (t + 1) htn p) (fun q ↦ ((S_act q.1 q.2).card : ℝ)) /
            (16 * √(d : ℝ) * (m_max : ℝ) ^ κ) ≤
          expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
      rw [← map_seqRestriction_eq_fixedSizeRestrictionPMF htn p, expectPMF_map,
        div_eq_inv_mul, ← expectPMF_const_mul]
      refine expectPMF_mono _ fun ⟨π, y⟩ ↦ ?_
      rw [← div_eq_inv_mul]
      exact active_lower_bound p π y κ d hd1 (S_act π y)
        (fun i hi ↦ (Finset.mem_filter.mp hi).2.1) (fun i hi ↦ (Finset.mem_filter.mp hi).2.2)
    have hstep_2B :
        α / ((2 ^ 35 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) * ((t : ℝ) / (n : ℝ)) ≤
          expectPMF (fixedSizeRestrictionPMF (t + 1) htn p) (restrictedBiasNorm p) := by
      have hnt_pos : (0 : ℝ) < ((n - t : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - t)
      have hratio : (t : ℝ) / (n : ℝ) ≤ ((t + 1 : ℕ) : ℝ) / ((n - t : ℕ) : ℝ) :=
        (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hnt_pos
          (by exact_mod_cast Nat.sub_le n t)).trans
          (div_le_div_of_nonneg_right (by push_cast; linarith) hnt_pos.le)
      have hd_div : (d : ℝ) / √(d : ℝ) = √(d : ℝ) :=
        (div_eq_iff hd_pos.ne').mpr (Real.mul_self_sqrt (Nat.cast_nonneg d)).symm
      have heq : ((t + 1 : ℕ) : ℝ) * ((d : ℝ) * ζ' * ξ / (2 * ((n - t : ℕ) : ℝ))) /
            (16 * √(d : ℝ) * (m_max : ℝ) ^ κ) =
          (((t + 1 : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) *
            ((ζ' * √(d : ℝ) * ξ) / (32 * (m_max : ℝ) ^ κ)) := by
        calc ((t + 1 : ℕ) : ℝ) * ((d : ℝ) * ζ' * ξ / (2 * ((n - t : ℕ) : ℝ))) /
              (16 * √(d : ℝ) * (m_max : ℝ) ^ κ)
            = (((t + 1 : ℕ) : ℝ) / ((n - t : ℕ) : ℝ)) *
                ((ζ' * ((d : ℝ) / √(d : ℝ)) * ξ) / (32 * (m_max : ℝ) ^ κ)) := by
              field_simp [hnt_pos.ne', hd_pos.ne', hm_pos.ne']; ring
          _ = _ := by rw [hd_div]
      have hprod_div : α / ((2 ^ 35 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) ≤
          (ζ' * √(d : ℝ) * ξ) / (32 * (m_max : ℝ) ^ κ) :=
        le_trans (le_of_eq (by field_simp [hm_pos.ne', hL_pos.ne']; ring))
          (div_le_div_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ 32 * (m_max : ℝ) ^ κ))
      have h2 : α / ((2 ^ 35 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) * ((t : ℝ) / (n : ℝ)) ≤
          ((t + 1 : ℕ) : ℝ) * ((d : ℝ) * ζ' * ξ / (2 * ((n - t : ℕ) : ℝ))) /
            (16 * √(d : ℝ) * (m_max : ℝ) ^ κ) := by
        rw [heq, mul_comm (α / _)]
        exact mul_le_mul hratio hprod_div (by positivity) (by positivity)
      exact h2.trans ((div_le_div_of_nonneg_right hcard_clean (by positivity)).trans hbias_lb)
    have hlow_2B : α / ((2 ^ 36 : ℝ) * (m_max : ℝ) ^ 5 * L_nmα ^ 7) * ((t : ℝ) / (n : ℝ)) ≤
        α / ((2 ^ 35 : ℝ) * (m_max : ℝ) ^ 3 * L_nmα ^ 7) * ((t : ℝ) / (n : ℝ)) := by
      refine mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left hα_pos.le (by positivity) ?_) (by positivity)
      have hm_le : (m_max : ℝ) ^ 3 ≤ (m_max : ℝ) ^ 5 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (by norm_num) hm_le (by positivity) (by positivity)) (by positivity)
    exact (hlow_2B.trans hstep_2B).trans (le_add_of_nonneg_left hnonneg_t)

end Case2ExpectationLowerBound

end Papers.arxiv_2302_09013
