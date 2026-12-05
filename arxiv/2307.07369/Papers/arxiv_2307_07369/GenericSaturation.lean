module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Todd Eisworth, "Galvin’s conjecture and
   weakly precipitous ideals", arXiv:2307.07369, https://arxiv.org/abs/2307.07369, DOI:
   https://doi.org/10.1090/proc/17299. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Forcing.GenericUltrafilter
public import Papers.arxiv_2307_07369.WinningPairs

/-!
# Generic Elementary Embeddings and Saturated Ideal Families

This module formalizes Section 2 (*Ideals, Filters, and Generic Elementary Embeddings*),
Subsection 4.2 (*Using a generic elementary embedding*), and Subsection 4.3 (winning pairs from a
partially well-founded generic elementary embedding) of Todd Eisworth, *Galvin's Conjecture and
Weakly Precipitous Ideals* (`arXiv:2307.07369`):
1. **Section 2 generic-ultrafilter correspondences**: `preNice_iff_vNormal`,
   `niceTo_iff_forcesExtWellOrdered`, `notMem_hopelessIdeal_iff_exists_le_forcesMem`, and
   `isDense_forcesExtOrderType` exposing Definition 2.1 and Proposition 2.2 on
   `Forcing.GenericUltrafilter`.
2. **Dense extraction of saturated pairs (`exists_denseBelow_isColorSaturatedOver_hopelessIdeal`)**:
   for any pre-nice pair `t = (P, Ḋ)` and finite coloring `c`, there exist `p : P` and colors
   `(i, j)` such that conditions `q ≤ p` whose hopeless ideal `t.hopelessIdeal q` admits an
   `(i, j)`-saturated pair of sets are dense below `p`.
3. **Dense subposet restriction (`exists_denseSubposet_isColorSaturatedFamily`)**: restricting a
   `κ`-nice pair `t` to a dense subposet below `p` yields a `κ`-nice pair `t'` whose hopeless-ideal
   family `t'.idealFamily` is `(i, j)`-saturated.
4. **Everywhere weakly precipitous saturated families (Corollary 4.10) and winning pairs
   (Theorem 4)**: `exists_isEverywhereWeaklyPrecipitous_isColorSaturatedFamily` and
   `exists_isWinningColorPair_of_isNiceTo`.

## Main declarations

- `Papers.arxiv_2307_07369.notMem_hopelessIdeal_iff_exists_le_forcesMem`
- `Papers.arxiv_2307_07369.preNice_iff_vNormal`
- `Papers.arxiv_2307_07369.niceTo_iff_forcesExtWellOrdered`
- `Papers.arxiv_2307_07369.isDense_forcesExtOrderType`
- `Papers.arxiv_2307_07369.exists_denseBelow_isColorSaturatedOver_hopelessIdeal`
- `Papers.arxiv_2307_07369.exists_denseSubposet_isColorSaturatedFamily`
- `Papers.arxiv_2307_07369.exists_isEverywhereWeaklyPrecipitous_isColorSaturatedFamily`
- `Papers.arxiv_2307_07369.exists_isWinningColorPair_of_isNiceTo`

## Source correspondence

- `main.tex` Sections 2, 4.2, and 4.3:
  - Definition 2.1 & Proposition 2.2: `notMem_hopelessIdeal_iff_exists_le_forcesMem`,
    `preNice_iff_vNormal`, `niceTo_iff_forcesExtWellOrdered`, `isDense_forcesExtOrderType`.
  - Lemma 4.7: `exists_denseBelow_isColorSaturatedOver_hopelessIdeal`.
  - Corollary 4.8: `exists_denseSubposet_isColorSaturatedFamily`.
  - Definition 4.9 & Corollary 4.10:
    `exists_isEverywhereWeaklyPrecipitous_isColorSaturatedFamily`.
  - Theorem 4: `exists_isWinningColorPair_of_isNiceTo`.
-/

@[expose] public section

open Cardinal Filter Forcing Order Set

universe u w

namespace Papers.arxiv_2307_07369

open Ideal

section GenericEmbeddingBasics

variable {P : Type*} [Preorder P] {Ω : Type u}

/-- Proposition 2.2(1): `A` is `t.hopelessIdeal p`-positive iff some `q ≤ p` forces `A ∈ Ḋ`. -/
theorem notMem_hopelessIdeal_iff_exists_le_forcesMem (t : GenericUltrafilter P Ω) (p : P)
    (A : Set Ω) : A ∉ t.hopelessIdeal p ↔ ∃ q ≤ p, t.ForcesMem q A :=
  GenericUltrafilter.notMem_hopelessIdeal_iff_exists_le_forcesMem

/-- Proposition 2.2(2): `(P, Ḋ)` is pre-nice iff `Ḋ` is forced to be a `V`-normal ultrafilter. -/
theorem preNice_iff_vNormal [Preorder Ω] (t : GenericUltrafilter P Ω) :
    t.IsPreNice ↔ t.IsVNormal :=
  GenericUltrafilter.isPreNice_iff_isVNormal

/-- Proposition 2.2(3): `(P, Ḋ)` is nice to `κ` iff `t` is pre-nice and for every `f : Ω → κ`,
`ext(f)` is forced to be well-ordered by `<_{Ḋ}`. -/
theorem niceTo_iff_forcesExtWellOrdered [Preorder Ω] (t : GenericUltrafilter P Ω)
    (κ : Cardinal.{u}) :
    t.IsNiceTo κ ↔
      t.IsPreNice ∧ ∀ f : Ω → Ordinal.{u}, (∀ x, f x < κ.ord) → t.ForcesExtWellOrdered f :=
  GenericUltrafilter.isNiceTo_iff_isPreNice_and_forall_forcesExtWellOrdered

/-- Proposition 2.2(4): if `(P, Ḋ)` is nice to `κ` and `f : Ω → κ`, then conditions deciding the
order-type of `ext(f)` are dense in `P`. -/
theorem isDense_forcesExtOrderType [Preorder Ω] {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}}
    (ht : t.IsNiceTo κ) {f : Ω → Ordinal.{u}} (hf : ∀ x, f x < κ.ord) :
    IsDense {q : P | ∃ δ, t.ForcesExtOrderType q f δ} :=
  ht.isDense_forcesExtOrderType hf

end GenericEmbeddingBasics

section DenseSaturation

variable {P : Type w} [Preorder P] {Ω : Type u} [LinearOrder Ω] [NoMaxOrder Ω]

/-- Lemma 4.7: if `t = (P, Ḋ)` is pre-nice and `c` is a finite coloring of unordered pairs on `Ω`,
then below any condition `p₀ : P` there exist `p ≤ p₀` and a pair of colors `(i, j)` such that the
set of `q ≤ p` for which `t.hopelessIdeal q` admits an `(i, j)`-saturated pair of sets is dense
below `p`. -/
theorem exists_denseBelow_isColorSaturatedOver_hopelessIdeal {κ : Type*} [Finite κ]
    {t : GenericUltrafilter P Ω} (ht : t.IsPreNice) (c : {p : Sym2 Ω // ¬ p.IsDiag} → κ)
    (p₀ : P) :
    ∃ (p : P) (_ : p ≤ p₀) (i j : κ),
      IsDenseBelow p
        {q : P | ∃ A B : Set Ω, IsColorSaturatedOver c (t.hopelessIdeal q) i j A B} := by
  classical
  by_contra hno
  have hstep : ∀ (i j : κ) {p : P}, p ≤ p₀ →
      ∃ q ≤ p, ∀ r ≤ q, ¬ ∃ A B : Set Ω, IsColorSaturatedOver c (t.hopelessIdeal r) i j A B := by
    intro i j p hpp₀
    have hnotDense : ¬ IsDenseBelow p
        {q : P | ∃ A B : Set Ω, IsColorSaturatedOver c (t.hopelessIdeal q) i j A B} :=
      fun hd ↦ hno ⟨p, hpp₀, i, j, hd⟩
    rw [isDenseBelow_iff] at hnotDense; push Not at hnotDense
    obtain ⟨q, hqp, hnone⟩ := hnotDense
    exact ⟨q, hqp, fun r hrq hex ↦ hnone r hrq hex⟩
  cases nonempty_fintype (κ × κ)
  have hall : ∀ s : Finset (κ × κ), ∃ q ≤ p₀, ∀ p ∈ s, ∀ r ≤ q,
      ¬ ∃ A B : Set Ω, IsColorSaturatedOver c (t.hopelessIdeal r) p.1 p.2 A B := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => exact ⟨p₀, le_rfl, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    | insert p₁ s _ ih =>
      obtain ⟨q, hqp₀, hs⟩ := ih
      obtain ⟨q', hq'q, hp₁⟩ := hstep p₁.1 p₁.2 hqp₀
      refine ⟨q', hq'q.trans hqp₀, fun p hp r hr ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hps
      · exact hp₁ r hr
      · exact hs p hps r (hr.trans hq'q)
  obtain ⟨q, _, huniv⟩ := hall Finset.univ
  obtain ⟨i, j, A, B, hsat⟩ := exists_isColorSaturatedOver_of_isFineNormal (ht q) c
  exact huniv (i, j) (Finset.mem_univ _) q le_rfl ⟨A, B, hsat⟩

/-- Corollary 4.8: if `t = (P, Ḋ)` is nice to `κ` (`[Nonempty P]`) and `c` is a finite coloring,
then restricting `t` to a dense subposet `DenseSubposet p D` yields a `κ`-nice pair `t'` with
greatest element `⊤` whose hopeless-ideal family `t'.idealFamily` is `(i, j)`-saturated. -/
theorem exists_denseSubposet_isColorSaturatedFamily [Nonempty P] {κ' : Type*} [Finite κ']
    {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}} (ht : t.IsNiceTo κ)
    (c : {p : Sym2 Ω // ¬ p.IsDiag} → κ') :
    ∃ (p : P) (D : Set P) (hd : IsDenseBelow p D) (hp : p ∈ D) (i j : κ'),
      let : OrderTop (DenseSubposet p D) := denseSubposetOrderTop hp
      (t.restrictDense hd).IsNiceTo κ ∧
        IsColorSaturatedFamily c i j (t.restrictDense hd).idealFamily := by
  let p₀ : P := Classical.arbitrary P
  obtain ⟨p, _, i, j, hd⟩ := exists_denseBelow_isColorSaturatedOver_hopelessIdeal ht.isPreNice c p₀
  let D : Set P := {q : P | ∃ A B : Set Ω, IsColorSaturatedOver c (t.hopelessIdeal q) i j A B}
  obtain ⟨p₁, hp₁p, hp₁D⟩ := hd p le_rfl
  let hd₁ : IsDenseBelow p₁ D := hd.mono_cond hp₁p
  let : OrderTop (DenseSubposet p₁ D) := denseSubposetOrderTop hp₁D
  refine ⟨p₁, D, hd₁, hp₁D, i, j, ht.restrictDense hd₁, ?_⟩
  refine ⟨?_, ?_⟩
  · rintro J ⟨q, rfl⟩
    exact (ht.restrictDense hd₁).isPreNice q
  · rintro J ⟨q, rfl⟩
    rw [GenericUltrafilter.hopelessIdeal_restrictDense]
    exact q.2.2

/-- Corollary 4.10: if `t = (P, Ḋ)` (`[Nonempty P]`) on
`(ℵ₁ : Cardinal.{u}).ord.ToType` is nice to `(2 ^ (2 ^ ℵ₁))⁺`, then for every finite coloring `c`
into `Fin l`, there exist colors `(i, j)` and an everywhere weakly precipitous
`(i, j)`-saturated family `𝕁` of fine normal ideals on `(ℵ₁ : Cardinal.{u}).ord.ToType`. -/
theorem exists_isEverywhereWeaklyPrecipitous_isColorSaturatedFamily.{w'}
    {P' : Type w'} [Preorder P'] [Nonempty P']
    {t : GenericUltrafilter P' (ℵ₁ : Cardinal.{u}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u})))))
    {l : ℕ}
    (c : {p : Sym2 (ℵ₁ : Cardinal.{u}).ord.ToType // ¬ p.IsDiag} → Fin l) :
    ∃ (i j : Fin l) (𝕁 : Set (Order.Ideal (Set (ℵ₁ : Cardinal.{u}).ord.ToType))),
      IsEverywhereWeaklyPrecipitous 𝕁 ∧ IsColorSaturatedFamily c i j 𝕁 := by
  have : NoMaxOrder (ℵ₁ : Cardinal.{u}).ord.ToType := Cardinal.noMaxOrder aleph0_lt_aleph_one.le
  obtain ⟨p, D, hd, hp, i, j, ht', hsat'⟩ := exists_denseSubposet_isColorSaturatedFamily ht c
  let : OrderTop (DenseSubposet p D) := denseSubposetOrderTop hp
  exact ⟨i, j, (t.restrictDense hd).idealFamily,
    ht'.isEverywhereWeaklyPrecipitous_idealFamily_aleph_one, hsat'⟩

/-- Theorem 4: if there exists a generic elementary embedding with critical point `ω₁`
well-founded out to the image of `(2 ^ (2 ^ ℵ₁))⁺` (witnessed by a nice pair `t` on
`(ℵ₁ : Cardinal.{0}).ord.ToType`), then for every `X : Set ℝ` of cardinality `ℵ₁` and every
finite coloring `c : {p : Sym2 X // ¬ p.IsDiag} → Fin l`, there is a winning pair of colors
`(i, j)` for `c`. -/
theorem exists_isWinningColorPair_of_isNiceTo.{w'}
    {P' : Type w'} [Preorder P'] [Nonempty P']
    {t : GenericUltrafilter P' (ℵ₁ : Cardinal.{0}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ (ℵ₁ : Cardinal.{0})))))
    {X : Set ℝ} (hX : #X = ℵ₁) {l : ℕ} (c : {p : Sym2 X // ¬ p.IsDiag} → Fin l) :
    ∃ i j : Fin l, SetIsWinningColorPair X c i j :=
  exists_isWinningColorPair_of_forall_equiv_aleph_one hX c fun e ↦
    exists_isEverywhereWeaklyPrecipitous_isColorSaturatedFamily ht (c ∘ sym2OffDiag e)

end DenseSaturation

end Papers.arxiv_2307_07369
