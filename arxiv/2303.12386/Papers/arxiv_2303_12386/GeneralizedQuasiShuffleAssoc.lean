module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masataka Satoh, "Generalized quasi-shuffle
   products", arXiv:2303.12386, https://arxiv.org/abs/2303.12386v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12386.GeneralizedQuasiShuffle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Structure Theory and Associativity of Generalized Quasi-Shuffle Products

Formalization of Section 3.1 (Lemmas 3.5 and 3.8, Propositions 3.6 and 3.7, Definition 3.9, and
Theorems 3.10 and 3.11) of Masataka Satoh, *Generalized quasi-shuffle products*
(`arXiv:2303.12386v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `IsFactorizableDia`, `diaLen`, `LemmaL1Condition`, `lemmaL1Condition_iff_diaLetter`:
  single-tail factorizability $a \diamond b = v \cdot t$ ($v \in \mathcal{R}L$,
  $t \in \mathrm{FreeMonoid}\,L$), word length $l(\alpha, \beta)$, and the letter-level
  tail-cancellation condition.
- `genQuasiShuffle_iterTail_iff`, `headOp_iterTailOp_mul_wordSingle`,
  `genQuasiShuffle_iterTail_word_iff`, `headOp_tailOp_eq_of_two_le_diaLen`,
  `tailOp_eq_headOp_tailOp_pow`, `diaSingle_assoc_of_card_le_two`: Lemma 3.5 (general-algebraic
  and literal basis-word forms), word-level head invariance under right basis multiplication,
  Proposition 3.6, Proposition 3.7, and Lemma 3.8.
- `IsAssocDia`, `isAssocDia_of_comm`, `isAssocDia_iff_diaLetter`, `isAssocDia_liftClassicalDia`,
  `genQuasiShuffle_assoc`, `genQuasiShuffleCommRing`, `genQuasiShuffleAlgebra`: associativity on
  $\diamond$ (Definition 3.9), classical specialization, Theorem 3.10, and Theorem 3.11.

## Source correspondence

- Lemma 3.5 (`main.tex:672-694`): `genQuasiShuffle_iterTail_iff`,
  `genQuasiShuffle_iterTail_word_iff`.
- Proposition 3.6 (`main.tex:762-768`): `headOp_tailOp_eq_of_two_le_diaLen`.
- Proposition 3.7 (`main.tex:791-796`): `tailOp_eq_headOp_tailOp_pow`.
- Lemma 3.8 (`main.tex:811-827`): `diaSingle_assoc_of_card_le_two`.
- Definition 3.9 (`main.tex:921-931`), Theorem 3.10 (`main.tex:935-939`), and Theorem 3.11
  (`main.tex:1013-1015`): `IsAssocDia`, `isAssocDia_of_comm`, `isAssocDia_liftClassicalDia`,
  `genQuasiShuffle_assoc`, `genQuasiShuffleCommRing`, `genQuasiShuffleAlgebra`.

## Formalization notes

See `README.md` (`## Formalization Notes`) and `GeneralizedQuasiShuffleExamples.lean` for
compiling counterexamples showing why single-tail factorizability (`IsFactorizableDia`), right-side
tail-cancellation symmetry for non-commutative $\diamond$, basis-word restriction (or factoring $x$
out of $F$) in Lemma 3.5, and $1 \le l(\alpha, \beta)$ in Proposition 3.7 are required.
-/

public section

namespace Papers.arxiv_2303_12386

section StructureTheory

variable {R : Type*} [CommRing R] {L : Type*}

/-- Single-tail factorizability: for all $a, b \in L$, $a \diamond b = v \cdot t$ for a linear
combination of letters $v \in \mathcal{R}L$ and a single tail word $t \in \mathrm{FreeMonoid}\,L$.
This subsumes every classical letter-valued product ($t = \mathbf{1}$) as well as all single-tail
higher-length products, while ruling out multi-tail sums and nonzero length-$0$ constants. -/
@[expose] def IsFactorizableDia (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) : Prop :=
  ∀ a b : L, ∃ (v : L →₀ R) (t : FreeMonoid L),
    diaSingle dia a b = lettersToWordAlgebra R L v * wordSingle t

private lemma wordSingle_one : wordSingle (R := R) (1 : FreeMonoid L) = 1 :=
  MonoidAlgebra.one_def.symm

/-- A single monomial $c \cdot w$ with $|w| \ge 1$ admits a single-tail factorization
$v \cdot t$ with $v \in \mathcal{R}L$ and $t \in \mathrm{FreeMonoid}\,L$. -/
theorem exists_factor_of_single_pos (c : R) (w : FreeMonoid L) (hlen : 1 ≤ w.toList.length) :
    ∃ (v : L →₀ R) (t : FreeMonoid L),
      MonoidAlgebra.single w c = lettersToWordAlgebra R L v * wordSingle t := by
  cases hl : w.toList with
  | nil => simp [hl] at hlen
  | cons d tl =>
    refine ⟨Finsupp.single d c, FreeMonoid.ofList tl, ?_⟩
    have hw : w = FreeMonoid.of d * FreeMonoid.ofList tl := by ext; simp [hl]
    rw [hw, lettersToWordAlgebra_single, MonoidAlgebra.single_mul_single, mul_one]

/-- Every classical letter-valued map $\diamond_0 : \mathcal{R}L \times \mathcal{R}L \to
\mathcal{R}L$ lifts to a single-tail factorizable map with trivial tail $t = \mathbf{1}$. -/
theorem isFactorizableDia_liftClassicalDia
    (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R)) :
    IsFactorizableDia (liftClassicalDia dia₀) := fun a b =>
  ⟨dia₀ (Finsupp.single a 1) (Finsupp.single b 1), 1, by
    rw [diaSingle_liftClassicalDia, wordSingle_one, mul_one]⟩

private lemma lettersToWordAlgebra_mul_wordSingle_coeff [DecidableEq (FreeMonoid L)]
    (v : L →₀ R) (t w : FreeMonoid L) :
    (lettersToWordAlgebra R L v * wordSingle t).coeff w =
      match w.toList with
      | [] => 0
      | d :: tl => if FreeMonoid.ofList tl = t then v d else 0 := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => cases h : w.toList <;> simp
  | add v₁ v₂ ih₁ ih₂ =>
    rw [map_add, add_mul, MonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂]
    cases h : w.toList with
    | nil => simp
    | cons d tl => dsimp only; split_ifs <;> simp
  | single a r =>
    rw [lettersToWordAlgebra_single, MonoidAlgebra.single_mul_single, mul_one,
      MonoidAlgebra.coeff_single, Finsupp.single_apply]
    cases h : w.toList with
    | nil =>
      have hne : FreeMonoid.of a * t ≠ w := fun heq => by
        have := congrArg FreeMonoid.toList heq; simp [h] at this
      simp [hne]
    | cons d tl =>
      have hw : w = FreeMonoid.of d * FreeMonoid.ofList tl := by ext; simp [h]
      have hiff : FreeMonoid.of a * t = w ↔ a = d ∧ t = FreeMonoid.ofList tl := by
        rw [hw, FreeMonoid.ext_iff]
        simp [FreeMonoid.ext_iff]
      by_cases htl : FreeMonoid.ofList tl = t
      · simp only [htl, ↓reduceIte, Finsupp.single_apply]
        by_cases had : a = d
        · subst had; simp [hw, htl]
        · simp [had, show FreeMonoid.of a * t ≠ w from fun h' => had (hiff.mp h').1]
      · simp [htl, show FreeMonoid.of a * t ≠ w from fun h' => htl (hiff.mp h').2.symm]

private lemma lettersToWordAlgebra_mul_wordSingle_coeff_of_mul (v : L →₀ R) (t : FreeMonoid L)
    (d : L) :
    (lettersToWordAlgebra R L v * wordSingle t).coeff (FreeMonoid.of d * t) = v d := by
  classical
  rw [lettersToWordAlgebra_mul_wordSingle_coeff]; simp

private lemma lettersToWordAlgebra_mul_wordSingle_eq_zero_iff (v : L →₀ R) (t : FreeMonoid L) :
    lettersToWordAlgebra R L v * wordSingle t = 0 ↔ v = 0 := by
  constructor
  · intro h; ext d
    have h0 := congrArg (fun x : WordAlgebra R L => x.coeff (FreeMonoid.of d * t)) h
    rw [lettersToWordAlgebra_mul_wordSingle_coeff_of_mul, MonoidAlgebra.coeff_zero,
      Finsupp.zero_apply] at h0
    exact h0
  · rintro rfl; simp

private lemma mem_support_lettersToWordAlgebra_mul_wordSingle {v : L →₀ R} {t w : FreeMonoid L}
    (hw : w ∈ (lettersToWordAlgebra R L v * wordSingle t).coeff.support) :
    ∃ d ∈ v.support, w = FreeMonoid.of d * t := by
  classical
  rw [Finsupp.mem_support_iff, lettersToWordAlgebra_mul_wordSingle_coeff] at hw
  cases h : w.toList with
  | nil => simp [h] at hw
  | cons d tl =>
    simp only [h] at hw
    split_ifs at hw with htl
    · refine ⟨d, Finsupp.mem_support_iff.mpr hw, ?_⟩
      ext; simp [h, ← htl]
    · exact False.elim (hw rfl)

private lemma headOp_lettersToWordAlgebra_mul_wordSingle (v : L →₀ R) (t : FreeMonoid L) :
    headOp R L (lettersToWordAlgebra R L v * wordSingle t) = lettersToWordAlgebra R L v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => simp [map_add, add_mul, ih₁, ih₂]
  | single a r =>
    rw [lettersToWordAlgebra_single, MonoidAlgebra.single_mul_single, mul_one, headOp_single,
      headWord_of_mul]

private lemma headOp_lettersToWordAlgebra (v : L →₀ R) :
    headOp R L (lettersToWordAlgebra R L v) = lettersToWordAlgebra R L v := by
  simpa [wordSingle_one] using headOp_lettersToWordAlgebra_mul_wordSingle v 1

private lemma tailOp_lettersToWordAlgebra_mul_wordSingle {v : L →₀ R} (hv : v ≠ 0)
    (t : FreeMonoid L) :
    tailOp (lettersToWordAlgebra R L v * wordSingle t) = wordSingle t := by
  classical
  have hne : v.support.Nonempty := Finsupp.support_nonempty_iff.mpr hv
  obtain ⟨d₀, hd₀⟩ := hne
  have himg : (lettersToWordAlgebra R L v * wordSingle t).coeff.support.image tailWord = {t} := by
    ext u
    simp only [Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨d, _, rfl⟩ := mem_support_lettersToWordAlgebra_mul_wordSingle hw
      exact tailWord_of_mul d t
    · intro hu; rw [hu]
      refine ⟨FreeMonoid.of d₀ * t, ?_, tailWord_of_mul d₀ t⟩
      rw [Finsupp.mem_support_iff, lettersToWordAlgebra_mul_wordSingle_coeff_of_mul]
      exact Finsupp.mem_support_iff.mp hd₀
  rw [tailOp_eq_sum_image, himg, Finset.sum_singleton]

private lemma iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle (k : ℕ) {v : L →₀ R}
    (hv : v ≠ 0) (t : FreeMonoid L) :
    iterTailOp (k + 1) (lettersToWordAlgebra R L v * wordSingle t) =
      wordSingle (tailWord^[k] t) := by
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  have h1 : (1 : R) ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hd₀
    (by simpa [h0] using (mul_one (v d₀)).symm)
  induction k with
  | zero => simpa [iterTailOp_succ_steps] using tailOp_lettersToWordAlgebra_mul_wordSingle hv t
  | succ k ih =>
    rw [iterTailOp_succ_steps, ih, tailOp_single_of_ne_zero _ h1,
      ← Function.iterate_succ_apply' tailWord]

private lemma wordToLetterVec_lettersToWordAlgebra (v : L →₀ R) :
    wordToLetterVec R L (lettersToWordAlgebra R L v) = v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | single a r =>
    rw [lettersToWordAlgebra_single, ← mul_one r, ← MonoidAlgebra.smul_single', map_smul,
      wordToLetterVec_letterSingle, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Single-tail factorizable maps satisfy $F(a \diamond b) R(a \diamond b) = a \diamond b$. -/
theorem headOp_mul_tailOp_of_factorizable
    {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) (a b : L) :
    headOp R L (diaSingle dia a b) * tailOp (diaSingle dia a b) = diaSingle dia a b := by
  obtain ⟨v, t, hw⟩ := hfac a b
  by_cases hv : v = 0
  · simp [hw, hv]
  · rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle,
      tailOp_lettersToWordAlgebra_mul_wordSingle hv]

/-- Word length $l(a, b)$ of $a \diamond b$ ($0$ when $a \diamond b = 0$, else $1 + |t|$). -/
noncomputable def diaLen (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (a b : L) : ℕ := by
  classical
  exact if _ : diaSingle dia a b = 0 then 0
    else 1 + (Classical.choose (Classical.choose_spec (hfac a b))).toList.length

theorem diaLen_eq_zero_of_eq_zero {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) {a b : L} (h : diaSingle dia a b = 0) :
    diaLen dia hfac a b = 0 := by simp [diaLen, h]

theorem diaLen_eq_of_factor {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) {a b : L} {v : L →₀ R} {t : FreeMonoid L}
    (hv : v ≠ 0) (hw : diaSingle dia a b = lettersToWordAlgebra R L v * wordSingle t) :
    diaLen dia hfac a b = 1 + t.toList.length := by
  classical
  have hne : diaSingle dia a b ≠ 0 := by
    rw [hw]; exact (lettersToWordAlgebra_mul_wordSingle_eq_zero_iff v t).not.mpr hv
  simp only [diaLen, hne, ↓reduceDIte]
  let v' := Classical.choose (hfac a b)
  let t' := Classical.choose (Classical.choose_spec (hfac a b))
  have hspec : diaSingle dia a b = lettersToWordAlgebra R L v' * wordSingle t' :=
    Classical.choose_spec (Classical.choose_spec (hfac a b))
  have hv' : v' ≠ 0 := fun h0 => hne (by simp [hspec, h0])
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  have h1 : (1 : R) ≠ 0 := fun h0 => Finsupp.mem_support_iff.mp hd₀
    (by simpa [h0] using (mul_one (v d₀)).symm)
  have htail : wordSingle (R := R) t' = wordSingle t := by
    rw [← tailOp_lettersToWordAlgebra_mul_wordSingle hv' t', ← hspec, hw,
      tailOp_lettersToWordAlgebra_mul_wordSingle hv t]
  have hteq : t' = t := (MonoidAlgebra.single_left_inj h1).mp htail
  exact congrArg (fun z : FreeMonoid L => 1 + z.toList.length) hteq

theorem diaLen_eq_of_single {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) {a b : L} {c : R} {w : FreeMonoid L}
    (hc : c ≠ 0) (hw : diaSingle dia a b = MonoidAlgebra.single w c)
    (hlen : 1 ≤ w.toList.length) :
    diaLen dia hfac a b = w.toList.length := by
  cases hl : w.toList with
  | nil => simp [hl] at hlen
  | cons d tl =>
    have hw_eq : w = FreeMonoid.of d * FreeMonoid.ofList tl := by ext; simp [hl]
    have hfac_eq : diaSingle dia a b =
        lettersToWordAlgebra R L (Finsupp.single d c) * wordSingle (FreeMonoid.ofList tl) := by
      rw [hw, hw_eq, lettersToWordAlgebra_single, MonoidAlgebra.single_mul_single, mul_one]
    have hv : Finsupp.single d c ≠ 0 := Finsupp.single_ne_zero.mpr hc
    rw [diaLen_eq_of_factor hfac hv hfac_eq]; simp; omega

theorem exists_factor_of_ne_zero {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) {a b : L} (hne : diaSingle dia a b ≠ 0) :
    ∃ (v : L →₀ R) (t : FreeMonoid L), v ≠ 0 ∧
      diaSingle dia a b = lettersToWordAlgebra R L v * wordSingle t ∧
      1 + t.toList.length = diaLen dia hfac a b := by
  obtain ⟨v, t, hw⟩ := hfac a b
  have hv : v ≠ 0 := fun h0 => hne (by simp [hw, h0])
  exact ⟨v, t, hv, hw, (diaLen_eq_of_factor hfac hv hw).symm⟩

theorem exists_factor_of_diaLen_pos {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) {a b : L} (hpos : 0 < diaLen dia hfac a b) :
    ∃ (v : L →₀ R) (t : FreeMonoid L), v ≠ 0 ∧
      diaSingle dia a b = lettersToWordAlgebra R L v * wordSingle t ∧
      1 + t.toList.length = diaLen dia hfac a b := by
  have hne : diaSingle dia a b ≠ 0 := fun h0 => by
    rw [diaLen_eq_zero_of_eq_zero hfac h0] at hpos; omega
  exact exists_factor_of_ne_zero hfac hne

/-- Under single-tail factorizability, $l(a, b) \le 1$ holds iff $a \diamond b \in \mathcal{R}L$. -/
theorem diaLen_le_one_iff_mem_range {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) (a b : L) :
    diaLen dia hfac a b ≤ 1 ↔ diaSingle dia a b ∈ Set.range (lettersToWordAlgebra R L) := by
  constructor
  · intro hle
    by_cases h0 : diaSingle dia a b = 0
    · exact ⟨0, by simp [h0]⟩
    · obtain ⟨v, t, hv, hw, hlen⟩ := exists_factor_of_ne_zero hfac h0
      have ht_len : t.toList.length = 0 := by omega
      have ht1 : t = 1 := by ext; cases h : t.toList <;> simp_all
      refine ⟨v, ?_⟩
      simpa [ht1, wordSingle_one] using hw.symm
  · rintro ⟨v, hv_eq⟩
    by_cases hv : v = 0
    · rw [diaLen_eq_zero_of_eq_zero hfac (by simp [← hv_eq, hv])]; omega
    · have hw : diaSingle dia a b = lettersToWordAlgebra R L v * wordSingle 1 := by
        simpa [wordSingle_one] using hv_eq.symm
      rw [diaLen_eq_of_factor hfac hv hw]; simp

private lemma tailWord_iter_toList (m : ℕ) (z : FreeMonoid L) :
    (tailWord^[m] z).toList = z.toList.drop m := by
  induction m generalizing z with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih]
    cases h : z.toList with
    | nil =>
      have hz1 : z = 1 := by ext; simp [h]
      simp [hz1]
    | cons a tl =>
      have hza : z = FreeMonoid.of a * FreeMonoid.ofList tl := by ext; simp [h]
      simp [hza]

private lemma tailWord_iter_decompose {w : FreeMonoid L} {k : ℕ} (hk : k < w.toList.length) :
    ∃ (d : L) (u : FreeMonoid L),
      tailWord^[k] w = FreeMonoid.of d * u ∧ tailWord^[k + 1] w = u := by
  have hdrop : (tailWord^[k] w).toList ≠ [] := by rw [tailWord_iter_toList]; simp [hk]
  cases hlist : (tailWord^[k] w).toList with
  | nil => exact False.elim (hdrop hlist)
  | cons d tl =>
    have hw : tailWord^[k] w = FreeMonoid.of d * FreeMonoid.ofList tl := by ext; simp [hlist]
    exact ⟨d, FreeMonoid.ofList tl, hw, by rw [Function.iterate_succ_apply', hw, tailWord_of_mul]⟩

/-- Letter-level tail-cancellation condition $\gamma \diamond F(R^{k'}(\alpha' \diamond \beta')) =
-\gamma F(R^{k'}(\alpha' \diamond \beta'))$ for $l(\alpha', \beta') \ge 2$ and
$1 \le k' < l(\alpha', \beta')$. -/
@[expose] def LemmaL1Condition (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) : Prop :=
  ∀ (a b c : L) (k' : ℕ), 2 ≤ diaLen dia hfac a b → 1 ≤ k' → k' < diaLen dia hfac a b →
    have : Nonempty L := ⟨a⟩
    diaSingle dia c (headLetter (iterTailOp k' (diaSingle dia a b))) =
      -(letterSingle c * headOp R L (iterTailOp k' (diaSingle dia a b)))

private lemma iterTailOp_eq_wordSingle_of_lt
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (a b : L) {k' : ℕ}
    (hk1 : 1 ≤ k') (hklt : k' < diaLen dia hfac a b) :
    Nontrivial R ∧ ∃ (d : L) (u : FreeMonoid L),
      iterTailOp k' (diaSingle dia a b) = wordSingle (FreeMonoid.of d * u) := by
  obtain ⟨v, t, hv, hw, hlen⟩ :=
    exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by omega⟩
  obtain ⟨d, u, htu, _⟩ := tailWord_iter_decompose (w := t) (k := m) (by omega)
  exact ⟨⟨⟨v d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩, d, u, by
    rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle m hv t, htu]⟩

/-- Head-letter-free equivalence for `LemmaL1Condition` phrased directly via `diaLetter` and
`headOp`. -/
theorem lemmaL1Condition_iff_diaLetter
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) :
    LemmaL1Condition dia hfac ↔
      ∀ (a b c : L) (k' : ℕ), 2 ≤ diaLen dia hfac a b → 1 ≤ k' → k' < diaLen dia hfac a b →
        diaLetter dia (letterSingle c) (headOp R L (iterTailOp k' (diaSingle dia a b))) =
          -(letterSingle c * headOp R L (iterTailOp k' (diaSingle dia a b))) := by
  have hpoint : ∀ (a b c : L) (k' : ℕ),
      2 ≤ diaLen dia hfac a b → 1 ≤ k' → k' < diaLen dia hfac a b →
      ((have : Nonempty L := ⟨a⟩
        diaSingle dia c (headLetter (iterTailOp k' (diaSingle dia a b))) =
          -(letterSingle c * headOp R L (iterTailOp k' (diaSingle dia a b)))) ↔
       diaLetter dia (letterSingle c) (headOp R L (iterTailOp k' (diaSingle dia a b))) =
         -(letterSingle c * headOp R L (iterTailOp k' (diaSingle dia a b)))) := by
    intro a b c k' h2 hk1 hklt
    let _ : Nonempty L := ⟨a⟩
    obtain ⟨_, d, u, hit⟩ := iterTailOp_eq_wordSingle_of_lt dia hfac a b hk1 hklt
    simp only [hit, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul,
      diaLetter_letterSingle]
  exact ⟨fun h a b c k' h2 hk1 hklt => (hpoint a b c k' h2 hk1 hklt).mp (h a b c k' h2 hk1 hklt),
    fun h a b c k' h2 hk1 hklt => (hpoint a b c k' h2 hk1 hklt).mpr (h a b c k' h2 hk1 hklt)⟩

private lemma single_mul_right_injective (u : FreeMonoid L) :
    Function.Injective (fun x : WordAlgebra R L => x * wordSingle u) := by
  intro x y hxy; ext w
  simpa [MonoidAlgebra.coeff_mul] using congrArg (fun f : WordAlgebra R L => f.coeff (w * u)) hxy

private lemma genQuasiShuffleWord_head_cancel
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (d : L) (h_cancel : ∀ e : L, diaSingle dia d e = -(letterSingle e * letterSingle d)) :
    ∀ (n : ℕ) (z v : FreeMonoid L), v.toList.length ≤ n →
      genQuasiShuffleWord dia (FreeMonoid.of d * z) v =
        letterSingle d * genQuasiShuffleWord dia z v
  | 0, z, v, hn => by
    have hv : v = 1 := by ext; cases h : v.toList <;> simp_all
    simp [hv, MonoidAlgebra.single_mul_single]
  | n + 1, z, v, hn => by
    cases hv : v.toList with
    | nil => simp [(by ext; simp [hv] : v = 1), MonoidAlgebra.single_mul_single]
    | cons e ys =>
      have hv_eq : v = FreeMonoid.of e * FreeMonoid.ofList ys := by ext; simp [hv]
      rw [hv_eq, genQuasiShuffleWord_of_mul,
        genQuasiShuffleWord_head_cancel dia d h_cancel n z _ (by simp [hv] at hn ⊢; omega),
        h_cancel e]
      simp only [neg_mul, ← mul_assoc, add_neg_cancel_right]

private lemma genQuasiShuffle_head_cancel_left
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (d : L) (h_cancel : ∀ e : L, diaSingle dia d e = -(letterSingle e * letterSingle d))
    (x y : WordAlgebra R L) :
    genQuasiShuffle dia (letterSingle d * x) y = letterSingle d * genQuasiShuffle dia x y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [mul_add, hx₁, hx₂]
  | single z r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp only [map_add (genQuasiShuffle dia _), mul_add, hy₁, hy₂]
    | single v s =>
      simp only [MonoidAlgebra.single_mul_single, one_mul, genQuasiShuffle_single_single,
        genQuasiShuffleWord_head_cancel dia d h_cancel _ z v le_rfl, mul_smul_comm]

/-- Equivalence between stripping iterated tails inside $\hat{\shuffle}$ and the letter-level
tail-cancellation condition $\gamma \diamond F(R^{k'}(\alpha' \diamond \beta')) =
-\gamma F(R^{k'}(\alpha' \diamond \beta'))$. -/
theorem genQuasiShuffle_iterTail_iff
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia) :
    (∀ (a b : L) (x y : WordAlgebra R L) (k : ℕ), 1 ≤ k → k < diaLen dia hfac a b →
      genQuasiShuffle dia (iterTailOp k (diaSingle dia a b) * x) y =
        headOp R L (iterTailOp k (diaSingle dia a b)) *
          genQuasiShuffle dia (iterTailOp (k + 1) (diaSingle dia a b) * x) y) ↔
    LemmaL1Condition dia hfac := by
  have hdecomp : ∀ (a b : L) (k : ℕ), 1 ≤ k → k < diaLen dia hfac a b →
      ∃ (d : L) (u : FreeMonoid L),
        iterTailOp k (diaSingle dia a b) = wordSingle (FreeMonoid.of d * u) ∧
        iterTailOp (k + 1) (diaSingle dia a b) = wordSingle u := by
    intro a b k hk1 hklt
    obtain ⟨v, t, hv, hw, hlen⟩ :=
      exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨d, u, htu, htu1⟩ := tailWord_iter_decompose (w := t) (k := m) (by omega)
    exact ⟨d, u, by rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle m hv t, htu],
      by rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle (m + 1) hv t, htu1]⟩
  constructor
  · intro h1 a b c k' h2 hk1 hklt
    let _ : Nonempty L := ⟨a⟩
    obtain ⟨v, _, hv, _, _⟩ :=
      exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
    obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
    have hnt : Nontrivial R := ⟨⟨v d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩
    obtain ⟨d, u, hit1, hit2⟩ := hdecomp a b k' hk1 hklt
    simp only [hit1, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul]
    have hinst := h1 a b 1 (letterSingle c) k' hk1 hklt
    rw [hit1, hit2, mul_one] at hinst
    simp only [headOp_single, headWord_of_mul, genQuasiShuffle_single_single,
      one_mul, one_smul] at hinst
    have hfc : FreeMonoid.of c = FreeMonoid.of c * 1 := (mul_one _).symm
    rw [hfc, genQuasiShuffleWord_of_mul] at hinst
    simp only [genQuasiShuffle_single_single, genQuasiShuffleWord_one_right, mul_one,
      one_smul] at hinst
    have hzero : (letterSingle c * letterSingle d + diaSingle dia d c) * wordSingle u = 0 := by
      calc (letterSingle c * letterSingle d + diaSingle dia d c) * wordSingle u
          = (letterSingle d * genQuasiShuffleWord dia u (FreeMonoid.of c) +
              letterSingle c * wordSingle (FreeMonoid.of d * u) +
              diaSingle dia d c * wordSingle u) -
              letterSingle d * genQuasiShuffleWord dia u (FreeMonoid.of c) := by
              simp [add_mul, mul_assoc, MonoidAlgebra.single_mul_single]; abel
        _ = 0 := sub_eq_zero.mpr hinst
    rw [hcomm c d]
    exact eq_neg_of_add_eq_zero_right (single_mul_right_injective u (hzero.trans (zero_mul _).symm))
  · intro hii a b x y k hk1 hklt
    let _ : Nonempty L := ⟨a⟩
    obtain ⟨v, _, hv, _, _⟩ :=
      exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
    obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
    have hnt : Nontrivial R := ⟨⟨v d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩
    obtain ⟨d, u, hit1, hit2⟩ := hdecomp a b k hk1 hklt
    have hcancel : ∀ e : L, diaSingle dia d e = -(letterSingle e * letterSingle d) := by
      intro e; rw [hcomm d e]
      have h := hii a b e k (by omega) hk1 hklt
      simpa only [hit1, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] using h
    have hsplit : wordSingle (R := R) (FreeMonoid.of d * u) = letterSingle d * wordSingle u := by
      simp [MonoidAlgebra.single_mul_single]
    rw [hit1, hit2, headOp_single, headWord_of_mul, hsplit, mul_assoc,
      genQuasiShuffle_head_cancel_left dia d hcancel]

/-- For $1 \le k < l(a, b)$ and any basis word $w \in \mathrm{FreeMonoid}\,L$, right-multiplying
$R^k(a \diamond b)$ by $w$ preserves its head operator $F$, so Satoh's word-level formula
$(R^k(\alpha \diamond \beta) w \hat{\shuffle} y) =
F(R^k(\alpha \diamond \beta) w)(R^{k+1}(\alpha \diamond \beta) w \hat{\shuffle} y)$ holds
literally for every basis word $w \in \mathrm{FreeMonoid}\,L$. -/
theorem headOp_iterTailOp_mul_wordSingle
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) {a b : L} {k : ℕ}
    (hk1 : 1 ≤ k) (hklt : k < diaLen dia hfac a b) (w : FreeMonoid L) :
    headOp R L (iterTailOp k (diaSingle dia a b) * wordSingle w) =
      headOp R L (iterTailOp k (diaSingle dia a b)) := by
  obtain ⟨v, t, hv, hw, hlen⟩ :=
    exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨d, u, htu, _⟩ := tailWord_iter_decompose (w := t) (k := m) (by omega)
  have hit : iterTailOp (m + 1) (diaSingle dia a b) = wordSingle (FreeMonoid.of d * u) := by
    rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle m hv t, htu]
  rw [hit, MonoidAlgebra.single_mul_single, mul_one, mul_assoc, headOp_single, headOp_single,
    headWord_of_mul, headWord_of_mul]

/-- Literal word-level form of Lemma 3.5 (`main.tex:681-685`) with `w` inside $F$:
for a commutative, single-tail factorizable map $\diamond$,
$(R^k(a \diamond b) w \hat{\shuffle} y) =
F(R^k(a \diamond b) w)(R^{k+1}(a \diamond b) w \hat{\shuffle} y)$ for all basis words $w$ and
$1 \le k < l(a, b)$ iff `LemmaL1Condition dia hfac`. -/
theorem genQuasiShuffle_iterTail_word_iff
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia) :
    (∀ (a b : L) (w : FreeMonoid L) (y : WordAlgebra R L) (k : ℕ),
      1 ≤ k → k < diaLen dia hfac a b →
      genQuasiShuffle dia (iterTailOp k (diaSingle dia a b) * wordSingle w) y =
        headOp R L (iterTailOp k (diaSingle dia a b) * wordSingle w) *
          genQuasiShuffle dia (iterTailOp (k + 1) (diaSingle dia a b) * wordSingle w) y) ↔
    LemmaL1Condition dia hfac := by
  constructor
  · intro hw
    refine (genQuasiShuffle_iterTail_iff dia hcomm hfac).mp ?_
    intro a b x y k hk1 hklt
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x₁ x₂ hx₁ hx₂ =>
      simp only [mul_add, map_add, LinearMap.add_apply, hx₁, hx₂]
    | single w r =>
      have hsr : MonoidAlgebra.single w r = r • wordSingle (R := R) w := by
        rw [wordSingle_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hsr, mul_smul_comm, mul_smul_comm, map_smul, LinearMap.smul_apply,
        map_smul, LinearMap.smul_apply, hw a b w y k hk1 hklt,
        headOp_iterTailOp_mul_wordSingle dia hfac hk1 hklt w, mul_smul_comm]
  · intro hii a b w y k hk1 hklt
    rw [headOp_iterTailOp_mul_wordSingle dia hfac hk1 hklt w]
    exact (genQuasiShuffle_iterTail_iff dia hcomm hfac).mpr hii a b (wordSingle w) y k hk1 hklt

/-- For a commutative, single-tail factorizable map $\diamond$ satisfying the tail-cancellation
condition, if $l(\alpha, \beta) \ge 2$ then any pair $(\gamma_1, \gamma_2)$ has either
$\gamma_1 \diamond \gamma_2 \in \mathcal{R}L$ or
$F(R(\alpha \diamond \beta)) = F(R(\gamma_1 \diamond \gamma_2))$. -/
theorem headOp_tailOp_eq_of_two_le_diaLen
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hii : LemmaL1Condition dia hfac) {a b g₁ g₂ : L}
    (h2 : 2 ≤ diaLen dia hfac a b) :
    diaSingle dia g₁ g₂ ∈ Set.range (lettersToWordAlgebra R L) ∨
      headOp R L (tailOp (diaSingle dia a b)) = headOp R L (tailOp (diaSingle dia g₁ g₂)) := by
  by_cases hg : diaLen dia hfac g₁ g₂ ≤ 1
  · exact Or.inl ((diaLen_le_one_iff_mem_range hfac g₁ g₂).mp hg)
  · right; let _ : Nonempty L := ⟨a⟩
    obtain ⟨v₁, t₁, hv₁, hw₁, hl₁⟩ :=
      exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
    obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv₁
    have hnt : Nontrivial R := ⟨⟨v₁ d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩
    obtain ⟨v₂, t₂, hv₂, hw₂, hl₂⟩ :=
      exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac g₁ g₂)
    obtain ⟨M₁, u₁, htu₁, _⟩ := tailWord_iter_decompose (w := t₁) (k := 0) (by omega)
    obtain ⟨M₂, u₂, htu₂, _⟩ := tailWord_iter_decompose (w := t₂) (k := 0) (by omega)
    simp only [Function.iterate_zero, id_eq] at htu₁ htu₂
    have ht1 : iterTailOp 1 (diaSingle dia a b) = wordSingle (FreeMonoid.of M₁ * u₁) := by
      rw [hw₁, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle 0 hv₁ t₁,
        Function.iterate_zero, id_eq, htu₁]
    have ht2 : iterTailOp 1 (diaSingle dia g₁ g₂) = wordSingle (FreeMonoid.of M₂ * u₂) := by
      rw [hw₂, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle 0 hv₂ t₂,
        Function.iterate_zero, id_eq, htu₂]
    have heq1 := hii a b M₂ 1 h2 le_rfl (by omega)
    simp only [ht1, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] at heq1
    have heq2 := hii g₁ g₂ M₁ 1 (by omega) le_rfl (by omega)
    simp only [ht2, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul,
      hcomm M₁ M₂] at heq2
    have hprod :
        letterSingle (R := R) M₂ * letterSingle M₁ = letterSingle M₁ * letterSingle M₂ :=
      neg_inj.mp (heq1.symm.trans heq2)
    simp only [MonoidAlgebra.single_mul_single, one_mul,
      MonoidAlgebra.single_left_inj (one_ne_zero (α := R))] at hprod
    have hM : M₁ = M₂ := by
      have hlist := congrArg FreeMonoid.toList hprod
      injection hlist with h1 _; exact h1.symm
    rw [iterTailOp_succ_steps, iterTailOp_zero_steps] at ht1 ht2
    rw [ht1, ht2, hM]
    simp only [headOp_single, headWord_of_mul]

/-- For a commutative, single-tail factorizable map $\diamond$ satisfying the tail-cancellation
condition, if $k = l(\alpha, \beta) \ge 1$ then
$R(\alpha \diamond \beta) = F(R(\alpha \diamond \beta))^{k - 1}$. -/
theorem tailOp_eq_headOp_tailOp_pow
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hii : LemmaL1Condition dia hfac) {a b : L} (hk : 1 ≤ diaLen dia hfac a b) :
    tailOp (diaSingle dia a b) =
      (headOp R L (tailOp (diaSingle dia a b))) ^ (diaLen dia hfac a b - 1) := by
  let _ : Nonempty L := ⟨a⟩
  obtain ⟨v, t, hv, hw, hlen⟩ :=
    exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac a b)
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hnt : Nontrivial R := ⟨⟨v d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩
  have ht_len : t.toList.length = diaLen dia hfac a b - 1 := by omega
  rw [hw, tailOp_lettersToWordAlgebra_mul_wordSingle hv t, headOp_single]
  cases htl : t.toList with
  | nil =>
    have hsub0 : diaLen dia hfac a b - 1 = 0 := by rw [← ht_len, htl]; rfl
    have ht1 : t = 1 := by ext; simp [htl]
    rw [hsub0, pow_zero, MonoidAlgebra.one_def, ht1]
  | cons M rest =>
    have hlen_t : (M :: rest).length = diaLen dia hfac a b - 1 := by rw [← htl, ht_len]
    have h2 : 2 ≤ diaLen dia hfac a b := by simp at hlen_t; omega
    have hdrop : ∀ m : ℕ, (tailWord^[m] t).toList = (M :: rest).drop m := by
      intro m; rw [tailWord_iter_toList, htl]
    have hidx : ∀ (i : ℕ) (hi : i < (M :: rest).length), (M :: rest)[i] = M := by
      intro i; induction i with
      | zero => intro _; rfl
      | succ i ihi =>
        intro hi
        obtain ⟨M₁, u₁, htu₁, _⟩ := tailWord_iter_decompose (w := t) (k := i) (by omega)
        obtain ⟨M₂, u₂, htu₂, _⟩ := tailWord_iter_decompose (w := t) (k := i + 1) (by omega)
        have hM1 : M₁ = (M :: rest)[i] := by
          have := congrArg FreeMonoid.toList htu₁
          rw [hdrop i, List.drop_eq_getElem_cons (l := M :: rest) (Nat.lt_of_succ_lt hi)] at this
          injection this with hhead _; exact hhead.symm
        have hM2 : M₂ = (M :: rest)[i + 1] := by
          have := congrArg FreeMonoid.toList htu₂
          rw [hdrop (i + 1)] at this
          change rest.drop i = M₂ :: u₂.toList at this
          rw [List.drop_eq_getElem_cons (l := rest) (by simp at hi; omega)] at this
          injection this with hhead _; exact hhead.symm
        have hit1 :
            iterTailOp (i + 1) (diaSingle dia a b) = wordSingle (FreeMonoid.of M₁ * u₁) := by
          rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle i hv t, htu₁]
        have hit2 :
            iterTailOp (i + 2) (diaSingle dia a b) = wordSingle (FreeMonoid.of M₂ * u₂) := by
          rw [hw, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle (i + 1) hv t, htu₂]
        have heq1 := hii a b M₂ (i + 1) h2 (by omega) (by omega)
        simp only [hit1, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] at heq1
        have heq2 := hii a b M₁ (i + 2) h2 (by omega) (by omega)
        simp only [hit2, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul,
          hcomm M₁ M₂] at heq2
        have hprod :
            letterSingle (R := R) M₂ * letterSingle M₁ = letterSingle M₁ * letterSingle M₂ :=
          neg_inj.mp (heq1.symm.trans heq2)
        simp only [MonoidAlgebra.single_mul_single, one_mul,
          MonoidAlgebra.single_left_inj (one_ne_zero (α := R))] at hprod
        have hMM : M₂ = M₁ := by
          have hlist := congrArg FreeMonoid.toList hprod
          injection hlist with h1 _
        rw [← hM2, hMM, hM1, ihi (by omega)]
    have hrest_rep : rest = List.replicate rest.length M :=
      List.eq_replicate_of_mem fun y hy => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy; exact hidx (i + 1) (Nat.succ_lt_succ hi)
    have hpow_list : ∀ k : ℕ, ((FreeMonoid.of M : FreeMonoid L) ^ k).toList = List.replicate k M :=
      fun k => by induction k with
        | zero => rfl
        | succ k ih => simp [pow_succ, ih, List.replicate_succ']
    have ht_pow : t = FreeMonoid.of M ^ (diaLen dia hfac a b - 1) := by
      rw [← hlen_t]; ext; rw [hpow_list, htl, List.length_cons, List.replicate_succ, ← hrest_rep]
    obtain ⟨k', hk'⟩ : ∃ k', diaLen dia hfac a b - 1 = k' + 1 :=
      ⟨diaLen dia hfac a b - 2, by omega⟩
    rw [ht_pow, hk', pow_succ', headWord_of_mul]
    clear hw hlen ht_len htl hlen_t h2 hdrop hidx hrest_rep ht_pow hk'
    induction k' with
    | zero => simp
    | succ m ihm =>
      rw [pow_succ, pow_succ, ← ihm, MonoidAlgebra.single_mul_single, one_mul, mul_assoc]

private lemma exists_fixed_tail_letter
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hii : LemmaL1Condition dia hfac) {x y : L} (h2 : 2 ≤ diaLen dia hfac x y) :
    ∃ (M : L) (_ : Nontrivial R),
      headOp R L (tailOp (diaSingle dia x y)) = letterSingle M ∧
      (∀ u : L, diaSingle dia u M = -(letterSingle u * letterSingle M)) ∧
      (∀ u : L, diaSingle dia M u = -(letterSingle u * letterSingle M)) := by
  let _ : Nonempty L := ⟨x⟩
  obtain ⟨vx, tx, hvx, hwx, hlx⟩ :=
    exists_factor_of_diaLen_pos hfac (by omega : 0 < diaLen dia hfac x y)
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hvx
  have hnt : Nontrivial R := ⟨⟨vx d₀, 0, Finsupp.mem_support_iff.mp hd₀⟩⟩
  cases htxl : tx.toList with
  | nil => simp [htxl] at hlx; omega
  | cons M restx =>
    have htx_eq : tx = FreeMonoid.of M * FreeMonoid.ofList restx := by ext; simp [htxl]
    have hit1 : iterTailOp 1 (diaSingle dia x y) =
        wordSingle (FreeMonoid.of M * FreeMonoid.ofList restx) := by
      rw [hwx, iterTailOp_succ_lettersToWordAlgebra_mul_wordSingle 0 hvx tx,
        Function.iterate_zero, id_eq, htx_eq]
    have hM_mul : ∀ u : L, diaSingle dia u M = -(letterSingle u * letterSingle M) := by
      intro u; have h := hii x y u 1 h2 le_rfl (by omega)
      simpa only [hit1, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] using h
    refine ⟨M, hnt, ?_, hM_mul, fun u => (hcomm M u).trans (hM_mul u)⟩
    rw [hwx, tailOp_lettersToWordAlgebra_mul_wordSingle hvx tx, htx_eq,
      headOp_single, headWord_of_mul]

private lemma diaLetter_lettersToWordAlgebra_left_of_cancel
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) {M : L}
    (hM : ∀ u : L, diaSingle dia u M = -(letterSingle u * letterSingle M))
    (v : L →₀ R) :
    diaLetter dia (lettersToWordAlgebra R L v) (letterSingle M) =
      -(lettersToWordAlgebra R L v * letterSingle M) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => simp [map_add, add_mul, ih₁, ih₂]; abel
  | single d r =>
    rw [lettersToWordAlgebra_single, ← mul_one r, ← MonoidAlgebra.smul_single',
      diaLetter_smul_left, diaLetter_letterSingle, hM d, smul_neg, smul_mul_assoc]

private lemma diaLetter_lettersToWordAlgebra_right_of_cancel
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L) {M : L}
    (hM : ∀ u : L, diaSingle dia M u = -(letterSingle u * letterSingle M))
    (v : L →₀ R) :
    diaLetter dia (letterSingle M) (lettersToWordAlgebra R L v) =
      -(lettersToWordAlgebra R L v * letterSingle M) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v₁ v₂ ih₁ ih₂ => simp [map_add, add_mul, ih₁, ih₂]; abel
  | single d r =>
    rw [lettersToWordAlgebra_single, ← mul_one r, ← MonoidAlgebra.smul_single',
      diaLetter_smul_right, diaLetter_letterSingle, hM d, smul_neg, smul_mul_assoc]

private lemma diaSingle_decomp_of_fixed_tail
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hii : LemmaL1Condition dia hfac) {x y : L} (h2 : 2 ≤ diaLen dia hfac x y)
    {M : L} (hhead_xy : headOp R L (tailOp (diaSingle dia x y)) = letterSingle M) (q u v : L) :
    ∃ (v₀ : L →₀ R) (n : ℕ),
      diaSingle dia u v = lettersToWordAlgebra R L v₀ * letterSingle M ^ n ∧
      diaLetter dia (letterSingle q) (headOp R L (diaSingle dia u v)) *
        tailOp (diaSingle dia u v) =
        diaLetter dia (letterSingle q) (lettersToWordAlgebra R L v₀) * letterSingle M ^ n := by
  by_cases huv0 : diaSingle dia u v = 0
  · exact ⟨0, 0, by simp [huv0], by simp [huv0]⟩
  · obtain ⟨v₀, t, hv₀, hw, hlen⟩ := exists_factor_of_ne_zero hfac huv0
    have h1uv : 1 ≤ diaLen dia hfac u v := by omega
    by_cases huv1 : diaLen dia hfac u v ≤ 1
    · have ht1 : t = 1 := by
        have ht_len : t.toList.length = 0 := by omega
        ext; cases h : t.toList <;> simp_all
      refine ⟨v₀, 0, by simpa [ht1, wordSingle_one] using hw, ?_⟩
      rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle,
        tailOp_lettersToWordAlgebra_mul_wordSingle hv₀, ht1, pow_zero, wordSingle_one]
    · have hp1 := headOp_tailOp_eq_of_two_le_diaLen dia hcomm hfac hii h2 (g₁ := u) (g₂ := v)
      have hhead_uv : headOp R L (tailOp (diaSingle dia u v)) = letterSingle M := by
        rcases hp1 with hmem | heq
        · have := (diaLen_le_one_iff_mem_range hfac u v).mpr hmem; omega
        · exact heq.symm.trans hhead_xy
      have hp2 := tailOp_eq_headOp_tailOp_pow dia hcomm hfac hii h1uv
      rw [hhead_uv] at hp2
      refine ⟨v₀, diaLen dia hfac u v - 1, ?_, ?_⟩
      · calc diaSingle dia u v
            = headOp R L (diaSingle dia u v) * tailOp (diaSingle dia u v) :=
                (headOp_mul_tailOp_of_factorizable hfac u v).symm
          _ = lettersToWordAlgebra R L v₀ * letterSingle M ^ (diaLen dia hfac u v - 1) := by
                rw [hp2, hw, headOp_lettersToWordAlgebra_mul_wordSingle]
      · rw [hp2, hw, headOp_lettersToWordAlgebra_mul_wordSingle]

/-- When $|L| \le 2$ and $\diamond$ is commutative and single-tail factorizable, the associativity
relation $(F(a \diamond b) \diamond c) R(a \diamond b) = (a \diamond F(b \diamond c))
R(b \diamond c)$ holds for $(a, b, c)$ provided that either $l(u, v) \le 1$ for all $u, v$ and
$F(F(a \diamond b) \diamond c) = F(a \diamond F(b \diamond c))$, or $\max l \ge 2$ and the
tail-cancellation condition holds. -/
theorem diaSingle_assoc_of_card_le_two [Fintype L] (hcard : Fintype.card L ≤ 2)
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (a b c : L)
    (hcond :
      ((∀ u v : L, diaLen dia hfac u v ≤ 1) →
        headOp R L (diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c)) =
          headOp R L (diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)))) ∧
      ((∃ x y : L, 2 ≤ diaLen dia hfac x y) → LemmaL1Condition dia hfac)) :
    diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
      tailOp (diaSingle dia a b) =
    diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
      tailOp (diaSingle dia b c) := by
  have hcomm1 : ∀ x y : WordAlgebra R L, diaLetter dia x y = diaLetter dia y x := by
    intro x y; rw [diaLetter_def, diaLetter_def, ← LinearMap.flip_apply,
      dia_flip_eq_of_isCommDia dia hcomm]
  by_cases hle1 : ∀ u v : L, diaLen dia hfac u v ≤ 1
  · have hhead_dia : ∀ (v₀ : L →₀ R) (w : L),
        headOp R L (diaLetter dia (lettersToWordAlgebra R L v₀) (letterSingle w)) =
          diaLetter dia (lettersToWordAlgebra R L v₀) (letterSingle w) := by
      intro v₀ w
      induction v₀ using Finsupp.induction_linear with
      | zero => simp
      | add v₁ v₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
      | single d r =>
        rw [lettersToWordAlgebra_single, ← mul_one r, ← MonoidAlgebra.smul_single',
          diaLetter_smul_left, diaLetter_letterSingle, map_smul]
        obtain ⟨v', hv'⟩ := (diaLen_le_one_iff_mem_range hfac d w).mp (hle1 d w)
        rw [← hv', headOp_lettersToWordAlgebra]
    have hlen1 : ∀ u v w : L,
        diaLetter dia (headOp R L (diaSingle dia u v)) (letterSingle w) *
          tailOp (diaSingle dia u v) =
        headOp R L (diaLetter dia (headOp R L (diaSingle dia u v)) (letterSingle w)) := by
      intro u v w; by_cases huv0 : diaSingle dia u v = 0
      · simp [huv0]
      · obtain ⟨v₀, t, hv₀, hw, hlen⟩ := exists_factor_of_ne_zero hfac huv0
        have ht1 : t = 1 := by
          have := hle1 u v
          have ht_len : t.toList.length = 0 := by omega
          ext; cases h : t.toList <;> simp_all
        rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle,
          tailOp_lettersToWordAlgebra_mul_wordSingle hv₀, ht1, wordSingle_one, mul_one,
          hhead_dia v₀ w]
    have hR : diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
        tailOp (diaSingle dia b c) =
        headOp R L (diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c))) := by
      rw [hcomm1 (letterSingle a) (headOp R L (diaSingle dia b c)), hlen1 b c a,
        hcomm1 _ (letterSingle a)]
    rw [hlen1 a b c, hR, hcond.1 hle1]
  · push Not at hle1; obtain ⟨x, y, hxy⟩ := hle1
    have h2 : 2 ≤ diaLen dia hfac x y := by omega
    have hii := hcond.2 ⟨x, y, h2⟩
    obtain ⟨M, hnt, hhead_xy, hM_mul, hM_left⟩ := exists_fixed_tail_letter dia hcomm hfac hii h2
    have hM_pair : ∀ u w : L,
        diaLetter dia (headOp R L (diaSingle dia u M)) (letterSingle w) *
          tailOp (diaSingle dia u M) = -(diaSingle dia u w * letterSingle M) := by
      intro u w; rw [hM_mul u, MonoidAlgebra.single_mul_single, one_mul,
        ← MonoidAlgebra.single_neg, headOp_single, headWord_of_mul,
        tailOp_single_of_ne_zero _ (neg_ne_zero.mpr (one_ne_zero (α := R))),
        tailWord_of_mul, MonoidAlgebra.single_neg, diaLetter_neg_left, diaLetter_letterSingle,
        neg_mul]
    have hM_pairR : ∀ u w : L,
        diaLetter dia (letterSingle u) (headOp R L (diaSingle dia M w)) *
          tailOp (diaSingle dia M w) = -(diaSingle dia u w * letterSingle M) := by
      intro u w; rw [hcomm1 (letterSingle u), hcomm M w, hM_pair w u, hcomm w u]
    by_cases hbM : b = M
    · rw [hbM, hM_pair a c, hM_pairR a c]
    · by_cases haM : a = M
      · by_cases hcM : c = M
        · rw [haM, hcM, hcomm1 _ (letterSingle M), hM_pairR M b,
            hcomm1 (letterSingle M), hM_pair b M, hcomm b M]
        · obtain ⟨v₀, n, hbc_eq, hbc_eval⟩ :=
            diaSingle_decomp_of_fixed_tail dia hcomm hfac hii h2 hhead_xy M b c
          rw [haM, hcomm1 _ (letterSingle c), hM_pairR c b, hcomm c b, hbc_eval, hbc_eq,
            diaLetter_lettersToWordAlgebra_right_of_cancel dia hM_left v₀]
          simp only [neg_mul, mul_assoc, ← pow_succ, ← pow_succ']
      · by_cases hcM : c = M
        · obtain ⟨v₀, n, hab_eq, hab_evalR⟩ :=
            diaSingle_decomp_of_fixed_tail dia hcomm hfac hii h2 hhead_xy M a b
          rw [hcM, hcomm1 _ (letterSingle M), hab_evalR,
            diaLetter_lettersToWordAlgebra_right_of_cancel dia hM_left v₀,
            hcomm1 (letterSingle a) (headOp R L (diaSingle dia b M)), hM_pair b a, hcomm b a,
            hab_eq]
          simp only [neg_mul, mul_assoc, ← pow_succ, ← pow_succ']
        · classical
          have hab : a = b := by
            by_contra hne
            have : ({M, a, b} : Finset L).card ≤ Fintype.card L := Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm haM, Ne.symm hbM]),
              Finset.card_pair hne] at this; omega
          have hbc : b = c := by
            by_contra hne
            have : ({M, b, c} : Finset L).card ≤ Fintype.card L := Finset.card_le_univ _
            rw [Finset.card_insert_of_notMem (by simp [Ne.symm hbM, Ne.symm hcM]),
              Finset.card_pair hne] at this; omega
          subst hab; subst hbc; rw [hcomm1 _ (letterSingle a)]

end StructureTheory

section AssociativityAndAlgebra

variable {R : Type*} [CommRing R] {L : Type*}

/-- Associativity condition on a single-tail factorizable bilinear map
$\diamond : \mathcal{R}L \times \mathcal{R}L \to \mathcal{R}\langle L \rangle$, requiring the
three-letter associativity equation and two-sided tail cancellation for $l(\alpha, \beta) \ge 2$. -/
@[expose] def IsAssocDia (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) : Prop :=
  (∀ a b c : L,
    diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
      tailOp (diaSingle dia a b) =
    diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
      tailOp (diaSingle dia b c)) ∧
  (∀ a b c : L, 2 ≤ diaLen dia hfac a b →
    have : Nonempty L := ⟨a⟩
    let d := headLetter (tailOp (diaSingle dia a b))
    diaSingle dia c d = -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))) ∧
    diaSingle dia d c = -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))))

/-- For commutative $\diamond$, the right-side $l(\alpha, \beta) \ge 2$ tail-cancellation equation
follows from the left-side one. -/
theorem isAssocDia_of_comm (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (h1 : ∀ a b c : L,
      diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
        tailOp (diaSingle dia a b) =
      diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
        tailOp (diaSingle dia b c))
    (h2 : ∀ a b c : L, 2 ≤ diaLen dia hfac a b →
      have : Nonempty L := ⟨a⟩
      diaSingle dia c (headLetter (tailOp (diaSingle dia a b))) =
        -(letterSingle c * headOp R L (tailOp (diaSingle dia a b)))) :
    IsAssocDia dia hfac :=
  ⟨h1, fun a b c hlen => ⟨h2 a b c hlen, (hcomm _ _).trans (h2 a b c hlen)⟩⟩

/-- Head-letter-free equivalence for `IsAssocDia` phrased directly via `diaLetter` and `headOp`. -/
theorem isAssocDia_iff_diaLetter
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) :
    IsAssocDia dia hfac ↔
      (∀ a b c : L,
        diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
          tailOp (diaSingle dia a b) =
        diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
          tailOp (diaSingle dia b c)) ∧
      (∀ a b c : L, 2 ≤ diaLen dia hfac a b →
        diaLetter dia (letterSingle c) (headOp R L (tailOp (diaSingle dia a b))) =
          -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))) ∧
        diaLetter dia (headOp R L (tailOp (diaSingle dia a b))) (letterSingle c) =
          -(letterSingle c * headOp R L (tailOp (diaSingle dia a b)))) := by
  have hpoint : ∀ (a b c : L), 2 ≤ diaLen dia hfac a b →
      ((have : Nonempty L := ⟨a⟩
        let d := headLetter (tailOp (diaSingle dia a b))
        diaSingle dia c d = -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))) ∧
        diaSingle dia d c = -(letterSingle c * headOp R L (tailOp (diaSingle dia a b)))) ↔
       (diaLetter dia (letterSingle c) (headOp R L (tailOp (diaSingle dia a b))) =
          -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))) ∧
        diaLetter dia (headOp R L (tailOp (diaSingle dia a b))) (letterSingle c) =
          -(letterSingle c * headOp R L (tailOp (diaSingle dia a b))))) := by
    intro a b c h2
    let _ : Nonempty L := ⟨a⟩
    obtain ⟨_, d, u, htail⟩ := iterTailOp_eq_wordSingle_of_lt dia hfac a b le_rfl (by omega)
    rw [iterTailOp_succ_steps, iterTailOp_zero_steps] at htail
    simp only [htail, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul,
      diaLetter_letterSingle]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun a b c hlen => (hpoint a b c hlen).mp (h2 a b c hlen)⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun a b c hlen => (hpoint a b c hlen).mpr (h2 a b c hlen)⟩⟩

/-- Every associative classical letter-valued map $\diamond_0 : \mathcal{R}L \times \mathcal{R}L
\to \mathcal{R}L$ satisfies `IsAssocDia` under its lift `liftClassicalDia`. -/
theorem isAssocDia_liftClassicalDia
    (dia₀ : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] (L →₀ R))
    (hass : ∀ a b c : L,
      dia₀ (dia₀ (Finsupp.single a 1) (Finsupp.single b 1)) (Finsupp.single c 1) =
        dia₀ (Finsupp.single a 1) (dia₀ (Finsupp.single b 1) (Finsupp.single c 1))) :
    IsAssocDia (liftClassicalDia dia₀) (isFactorizableDia_liftClassicalDia dia₀) := by
  have hfac := isFactorizableDia_liftClassicalDia dia₀
  have h_lift : ∀ (x y : L →₀ R),
      liftClassicalDia dia₀ x y = lettersToWordAlgebra R L (dia₀ x y) := by
    intro x y
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ h₁ h₂ => simp [h₁, h₂]
    | single a r =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ g₁ g₂ => simp [g₁, g₂]
      | single b s =>
        have h1 : Finsupp.single a r = r • Finsupp.single a 1 := by simp
        have h2 : Finsupp.single b s = s • Finsupp.single b 1 := by simp
        simp only [h1, h2, map_smul, LinearMap.smul_apply, ← diaSingle_def,
          diaSingle_liftClassicalDia]
  have hle1 : ∀ a b : L, diaLen (liftClassicalDia dia₀) hfac a b ≤ 1 := fun a b =>
    (diaLen_le_one_iff_mem_range hfac a b).mpr
      ⟨dia₀ (Finsupp.single a 1) (Finsupp.single b 1), (diaSingle_liftClassicalDia dia₀ a b).symm⟩
  refine ⟨fun a b c => ?_, fun a b _ h2 => by have := hle1 a b; omega⟩
  have heval : ∀ (u v w : L),
      diaLetter (liftClassicalDia dia₀)
        (headOp R L (diaSingle (liftClassicalDia dia₀) u v)) (letterSingle w) *
        tailOp (diaSingle (liftClassicalDia dia₀) u v) =
      lettersToWordAlgebra R L
        (dia₀ (dia₀ (Finsupp.single u 1) (Finsupp.single v 1)) (Finsupp.single w 1)) := by
    intro u v w
    set v₀ := dia₀ (Finsupp.single u 1) (Finsupp.single v 1)
    have hds : diaSingle (liftClassicalDia dia₀) u v = lettersToWordAlgebra R L v₀ :=
      diaSingle_liftClassicalDia dia₀ u v
    by_cases hv : v₀ = 0
    · simp [hds, hv]
    · have hw : diaSingle (liftClassicalDia dia₀) u v =
          lettersToWordAlgebra R L v₀ * wordSingle 1 := by
        simpa [wordSingle_one] using hds
      rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle,
        tailOp_lettersToWordAlgebra_mul_wordSingle hv, wordSingle_one, mul_one,
        diaLetter_def, wordToLetterVec_lettersToWordAlgebra, wordToLetterVec_letterSingle,
        h_lift]
  have hevalR : ∀ (u v w : L),
      diaLetter (liftClassicalDia dia₀)
        (letterSingle u) (headOp R L (diaSingle (liftClassicalDia dia₀) v w)) *
        tailOp (diaSingle (liftClassicalDia dia₀) v w) =
      lettersToWordAlgebra R L
        (dia₀ (Finsupp.single u 1) (dia₀ (Finsupp.single v 1) (Finsupp.single w 1))) := by
    intro u v w
    set v₀ := dia₀ (Finsupp.single v 1) (Finsupp.single w 1)
    have hds : diaSingle (liftClassicalDia dia₀) v w = lettersToWordAlgebra R L v₀ :=
      diaSingle_liftClassicalDia dia₀ v w
    by_cases hv : v₀ = 0
    · simp [hds, hv]
    · have hw : diaSingle (liftClassicalDia dia₀) v w =
          lettersToWordAlgebra R L v₀ * wordSingle 1 := by
        simpa [wordSingle_one] using hds
      rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle,
        tailOp_lettersToWordAlgebra_mul_wordSingle hv, wordSingle_one, mul_one,
        diaLetter_def, wordToLetterVec_lettersToWordAlgebra, wordToLetterVec_letterSingle,
        h_lift]
  rw [heval, hevalR, hass a b c]

private lemma freeMonoid_comm_of_eq_pow (M : L) :
    ∀ (n : ℕ) (u : FreeMonoid L), u.toList.length ≤ n →
      FreeMonoid.of M * u = u * FreeMonoid.of M → u = FreeMonoid.of M ^ u.toList.length
  | 0, u, hn, _ => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    simp [hu]
  | n + 1, u, hn, hcomm => by
    cases hl : u.toList with
    | nil => simp [(by ext; simp [hl] : u = 1)]
    | cons x xs =>
      have hu : u = FreeMonoid.of x * FreeMonoid.ofList xs := by ext; simp [hl]
      have hlist := congrArg FreeMonoid.toList (hu ▸ hcomm)
      simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
        List.cons.injEq] at hlist
      rcases hlist with ⟨rfl, hrest⟩
      have hcomm' :
          FreeMonoid.of M * FreeMonoid.ofList xs = FreeMonoid.ofList xs * FreeMonoid.of M := by
        apply FreeMonoid.ext; simpa [FreeMonoid.toList_mul] using hrest
      have ih :=
        freeMonoid_comm_of_eq_pow M n (FreeMonoid.ofList xs) (by simp [hl] at hn; omega) hcomm'
      rw [hu, ih]; simp [pow_succ']

private lemma genQuasiShuffle_tailOp_left (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac)
    {a b : L} (hne : diaSingle dia a b ≠ 0) (x y : WordAlgebra R L) :
    genQuasiShuffle dia (tailOp (diaSingle dia a b) * x) y =
      tailOp (diaSingle dia a b) * genQuasiShuffle dia x y := by
  let _ : Nonempty L := ⟨a⟩
  obtain ⟨v, t, hv, hw, hlen⟩ := exists_factor_of_ne_zero hfac hne
  obtain ⟨d₀, hd₀⟩ := Finsupp.support_nonempty_iff.mpr hv
  have hv_d₀ : v d₀ ≠ 0 := Finsupp.mem_support_iff.mp hd₀
  have hnt : Nontrivial R := ⟨⟨v d₀, 0, hv_d₀⟩⟩
  rw [hw, tailOp_lettersToWordAlgebra_mul_wordSingle hv t]
  cases htl : t.toList with
  | nil =>
    have ht1 : t = 1 := by ext; simp [htl]
    rw [ht1]; change genQuasiShuffle dia (1 * x) y = 1 * genQuasiShuffle dia x y
    rw [one_mul, one_mul]
  | cons M rest =>
    let u := FreeMonoid.ofList rest
    have ht_eq : t = FreeMonoid.of M * u := by ext; simp [htl, u]
    have h2 : 2 ≤ diaLen dia hfac a b := by simp [htl] at hlen; omega
    have htail_ab : tailOp (diaSingle dia a b) = wordSingle (FreeMonoid.of M * u) := by
      rw [hw, tailOp_lettersToWordAlgebra_mul_wordSingle hv t, ht_eq]
    have hM_left : ∀ e : L, diaSingle dia e M = -(letterSingle e * letterSingle M) := fun e => by
      have h := (hass.2 a b e h2).1
      simpa only [htail_ab, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] using h
    have hM_right : ∀ e : L, diaSingle dia M e = -(letterSingle e * letterSingle M) := fun e => by
      have h := (hass.2 a b e h2).2
      simpa only [htail_ab, headLetter_wordSingle_of_mul, headOp_single, headWord_of_mul] using h
    have hassM := hass.1 a b M
    have hhead_ab : headOp R L (diaSingle dia a b) = lettersToWordAlgebra R L v := by
      rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle]
    have hbM : diaSingle dia b M =
        MonoidAlgebra.single (FreeMonoid.of b * FreeMonoid.of M) (-1) := by
      rw [hM_left b, MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.single_neg]
    have hhead_bM : headOp R L (diaSingle dia b M) = -letterSingle b := by
      rw [hbM, headOp_single, headWord_of_mul, MonoidAlgebra.single_neg]
    have htail_bM : tailOp (diaSingle dia b M) = letterSingle M := by
      rw [hbM, tailOp_single_of_ne_zero _ (neg_ne_zero.mpr one_ne_zero), tailWord_of_mul]
    rw [hhead_ab, htail_ab, hhead_bM, htail_bM,
      diaLetter_lettersToWordAlgebra_left_of_cancel dia hM_left v,
      diaLetter_neg_right, diaLetter_letterSingle, hw, ht_eq] at hassM
    simp only [neg_mul, mul_assoc] at hassM
    have hpos_eq :
        lettersToWordAlgebra R L v * wordSingle (FreeMonoid.of M * (FreeMonoid.of M * u)) =
        lettersToWordAlgebra R L v * wordSingle (FreeMonoid.of M * u * FreeMonoid.of M) := by
      have h' := neg_inj.mp hassM
      simpa only [MonoidAlgebra.single_mul_single, one_mul, mul_assoc] using h'
    have hmem_rhs : FreeMonoid.of d₀ * (FreeMonoid.of M * u * FreeMonoid.of M) ∈
        (lettersToWordAlgebra R L v *
          wordSingle (FreeMonoid.of M * (FreeMonoid.of M * u))).coeff.support := by
      rw [hpos_eq, Finsupp.mem_support_iff, lettersToWordAlgebra_mul_wordSingle_coeff_of_mul]
      exact hv_d₀
    obtain ⟨d₁, _, hword_eq⟩ := mem_support_lettersToWordAlgebra_mul_wordSingle hmem_rhs
    have hlist_eq := congrArg FreeMonoid.toList hword_eq
    simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.cons_append,
      List.cons.injEq] at hlist_eq
    have hu_comm : FreeMonoid.of M * u = u * FreeMonoid.of M := by
      apply FreeMonoid.ext; simpa [FreeMonoid.toList_mul] using (List.cons.inj hlist_eq.2).2.symm
    have hu_pow := freeMonoid_comm_of_eq_pow M u.toList.length u le_rfl hu_comm
    have ht_pow : wordSingle (R := R) t = letterSingle M ^ (u.toList.length + 1) := by
      rw [MonoidAlgebra.single_pow, one_pow]
      congr 1; rw [ht_eq, pow_succ']; exact congrArg (FreeMonoid.of M * ·) hu_pow
    rw [ht_pow]
    induction (u.toList.length + 1) with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, genQuasiShuffle_head_cancel_left dia M hM_right, ih, mul_assoc]

private lemma diaLetter_flip {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (x y : WordAlgebra R L) : diaLetter dia.flip x y = diaLetter dia y x := by
  simp only [diaLetter_def, LinearMap.flip_apply]
private lemma isFac_flip {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) : IsFactorizableDia dia.flip := fun a b => by
  simpa only [diaSingle_flip] using hfac b a
private lemma diaLen_flip {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) (a b : L) :
    diaLen dia.flip (isFac_flip hfac) a b = diaLen dia hfac b a := by
  by_cases h0 : diaSingle dia b a = 0
  · rw [diaLen_eq_zero_of_eq_zero (isFac_flip hfac) (by simpa only [diaSingle_flip] using h0),
      diaLen_eq_zero_of_eq_zero hfac h0]
  · obtain ⟨v, t, hv, hw, _⟩ := exists_factor_of_ne_zero hfac h0
    rw [diaLen_eq_of_factor (isFac_flip hfac) hv (by simpa only [diaSingle_flip] using hw),
      diaLen_eq_of_factor hfac hv hw]
private lemma isAssocDia_flip {dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L}
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac) :
    IsAssocDia dia.flip (isFac_flip hfac) :=
  ⟨fun a b c => by
      simpa only [diaSingle_flip, diaLetter_flip] using (hass.1 c b a).symm,
    fun a b c hlen => by
      rw [diaLen_flip hfac] at hlen
      have h := hass.2 b a c hlen
      simpa only [diaSingle_flip] using And.intro h.2 h.1⟩

private lemma genQuasiShuffle_diaSingle_mul_left
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac) (a b c : L)
    (X W : WordAlgebra R L) :
    genQuasiShuffle dia (diaSingle dia a b * X) (letterSingle c * W) =
      diaSingle dia a b * genQuasiShuffle dia X (letterSingle c * W) +
      letterSingle c * genQuasiShuffle dia (diaSingle dia a b * X) W +
      diaLetter dia (headOp R L (diaSingle dia a b)) (letterSingle c) *
        (tailOp (diaSingle dia a b) * genQuasiShuffle dia X W) := by
  by_cases hab0 : diaSingle dia a b = 0
  · simp [hab0]
  · obtain ⟨v, t, hv, hw, _⟩ := exists_factor_of_ne_zero hfac hab0
    have htail_ab : tailOp (diaSingle dia a b) = wordSingle t := by
      rw [hw, tailOp_lettersToWordAlgebra_mul_wordSingle hv t]
    have hhead_ab : headOp R L (diaSingle dia a b) = lettersToWordAlgebra R L v := by
      rw [hw, headOp_lettersToWordAlgebra_mul_wordSingle]
    have hT_left : ∀ U V : WordAlgebra R L,
        genQuasiShuffle dia (wordSingle t * U) V = wordSingle t * genQuasiShuffle dia U V := by
      intro U V
      simpa only [htail_ab] using genQuasiShuffle_tailOp_left dia hfac hass hab0 U V
    rw [hhead_ab, htail_ab, hw]
    clear hv hw hhead_ab htail_ab
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ ih₁ ih₂ =>
      simp only [map_add, add_mul, LinearMap.add_apply, mul_add, diaLetter_add_left, ih₁, ih₂]
      abel
    | single d r =>
      rw [lettersToWordAlgebra_single, ← mul_one r, ← MonoidAlgebra.smul_single']
      simp only [smul_mul_assoc, map_smul, LinearMap.smul_apply, mul_assoc,
        diaLetter_smul_left, diaLetter_letterSingle]
      rw [genQuasiShuffle_letterSingle_mul, hT_left, hT_left]
      simp only [smul_add, mul_smul_comm]

private lemma genQuasiShuffle_diaSingle_mul_right
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac) (a b c : L)
    (U Y : WordAlgebra R L) :
    genQuasiShuffle dia (letterSingle a * U) (diaSingle dia b c * Y) =
      letterSingle a * genQuasiShuffle dia U (diaSingle dia b c * Y) +
      diaSingle dia b c * genQuasiShuffle dia (letterSingle a * U) Y +
      diaLetter dia (letterSingle a) (headOp R L (diaSingle dia b c)) *
        (tailOp (diaSingle dia b c) * genQuasiShuffle dia U Y) := by
  have hL := genQuasiShuffle_diaSingle_mul_left dia.flip (isFac_flip hfac)
    (isAssocDia_flip hfac hass) c b a Y U
  simp only [diaSingle_flip, diaLetter_flip, genQuasiShuffle_flip] at hL
  rw [hL]; abel

private lemma mem_support_single_add {w w' : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hw' : w' ∈ f.coeff.support) :
    w' ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  have hne : w' ≠ w := fun h => hnot (h ▸ hw')
  rw [Finsupp.mem_support_iff] at hw' ⊢
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, Ne.symm hne, hw']

private lemma self_mem_support_single_add {w : FreeMonoid L} {r : R} {f : WordAlgebra R L}
    (hnot : w ∉ f.coeff.support) (hr0 : r ≠ 0) :
    w ∈ (MonoidAlgebra.single w r + f).coeff.support := by
  classical
  rw [Finsupp.mem_support_iff] at hnot ⊢; push Not at hnot
  simp [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_single, hnot, hr0]

private theorem genQuasiShuffleWord_assoc_aux
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac) :
    ∀ (n : ℕ) (u v w : FreeMonoid L),
      u.toList.length + v.toList.length + w.toList.length ≤ n →
      genQuasiShuffle dia (genQuasiShuffleWord dia u v) (wordSingle w) =
        genQuasiShuffle dia (wordSingle u) (genQuasiShuffleWord dia v w)
  | 0, u, v, w, hn => by
    have hu : u = 1 := by ext; cases h : u.toList <;> simp_all
    simp [hu, ← MonoidAlgebra.one_def]
  | n + 1, u, v, w, hn => by
    have ih : ∀ (x y z : WordAlgebra R L),
        (∀ u' ∈ x.coeff.support, ∀ v' ∈ y.coeff.support, ∀ w' ∈ z.coeff.support,
          u'.toList.length + v'.toList.length + w'.toList.length <
            u.toList.length + v.toList.length + w.toList.length) →
        genQuasiShuffle dia (genQuasiShuffle dia x y) z =
          genQuasiShuffle dia x (genQuasiShuffle dia y z) := by
      intro x y z hlt
      induction x using MonoidAlgebra.induction generalizing y z with
      | zero => simp
      | single_add u' r' x' hr' hr0 ihx =>
        simp only [map_add, LinearMap.add_apply, ihx y z fun u'' hu'' v' hv' w' hw' =>
          hlt u'' (mem_support_single_add hr' hu'') v' hv' w' hw']
        congr 1; induction y using MonoidAlgebra.induction generalizing z with
        | zero => simp
        | single_add v' s' y' hs' hs0 ihy =>
          simp only [map_add, LinearMap.add_apply, ihy z fun u'' hu'' v'' hv'' w' hw' =>
            hlt u'' hu'' v'' (mem_support_single_add hs' hv'') w' hw']
          congr 1; induction z using MonoidAlgebra.induction with
          | zero => simp
          | single_add w' t' z' ht' ht0 ihz =>
            have hlt' := hlt u' (self_mem_support_single_add hr' hr0)
              v' (self_mem_support_single_add hs' hs0) w' (self_mem_support_single_add ht' ht0)
            simp only [map_add, ihz fun u'' hu'' v'' hv'' w'' hw'' =>
              hlt u'' hu'' v'' hv'' w'' (mem_support_single_add ht' hw'')]
            congr 1
            simp only [genQuasiShuffle_single_single, (by ext; simp : MonoidAlgebra.single w' t' =
              t' • wordSingle w'), (by ext; simp : MonoidAlgebra.single u' r' = r' • wordSingle u'),
              map_smul, LinearMap.smul_apply, smul_smul]
            congr 1; · ring
            · exact genQuasiShuffleWord_assoc_aux dia hfac hass n u' v' w' (by omega)
    cases hu : u.toList with
    | nil => simp [(by ext; simp [hu] : u = 1), ← MonoidAlgebra.one_def]
    | cons a xs =>
      cases hv : v.toList with
      | nil => simp [(by ext; simp [hv] : v = 1)]
      | cons b ys =>
        cases hw : w.toList with
        | nil => simp [(by ext; simp [hw] : w = 1), ← MonoidAlgebra.one_def]
        | cons c zs =>
          have hu_eq : u = FreeMonoid.ofList (a :: xs) := by ext; simp [hu]
          have hv_eq : v = FreeMonoid.ofList (b :: ys) := by ext; simp [hv]
          have hw_eq : w = FreeMonoid.ofList (c :: zs) := by ext; simp [hw]
          have hsupp_len : ∀ (l : List L) (z' : FreeMonoid L),
              z' ∈ (wordSingle (R := R) (FreeMonoid.ofList l)).coeff.support →
              z'.toList.length = l.length := by
            classical
            intro l z' hz'
            simp only [MonoidAlgebra.coeff_single, Finsupp.mem_support_iff] at hz'
            rw [Finsupp.single_apply] at hz'; split_ifs at hz' with h
            · subst h; simp
            · simp at hz'
          have ih3 : ∀ l₁ l₂ l₃ : List L,
              l₁.length + l₂.length + l₃.length <
                (a :: xs).length + (b :: ys).length + (c :: zs).length →
              genQuasiShuffle dia (genQuasiShuffle dia (wordSingle (FreeMonoid.ofList l₁))
                (wordSingle (FreeMonoid.ofList l₂))) (wordSingle (FreeMonoid.ofList l₃)) =
              genQuasiShuffle dia (wordSingle (FreeMonoid.ofList l₁))
                (genQuasiShuffle dia (wordSingle (FreeMonoid.ofList l₂))
                  (wordSingle (FreeMonoid.ofList l₃))) := fun l₁ l₂ l₃ hlen =>
            ih _ _ _ fun u' hu' v' hv' w' hw' => by
              rw [hsupp_len l₁ u' hu', hsupp_len l₂ v' hv', hsupp_len l₃ w' hw']
              simp [hu, hv, hw] at hlen ⊢; omega
          let U := wordSingle (R := R) (FreeMonoid.ofList xs)
          let V := wordSingle (R := R) (FreeMonoid.ofList ys)
          let W := wordSingle (R := R) (FreeMonoid.ofList zs)
          let AU := wordSingle (R := R) (FreeMonoid.ofList (a :: xs))
          let BV := wordSingle (R := R) (FreeMonoid.ofList (b :: ys))
          let CW := wordSingle (R := R) (FreeMonoid.ofList (c :: zs))
          have hAU : AU = letterSingle a * U := by simp [AU, U, MonoidAlgebra.single_mul_single]
          have hBV : BV = letterSingle b * V := by simp [BV, V, MonoidAlgebra.single_mul_single]
          have hCW : CW = letterSingle c * W := by simp [CW, W, MonoidAlgebra.single_mul_single]
          have h_ab : genQuasiShuffle dia AU BV =
              letterSingle a * genQuasiShuffle dia U BV +
              letterSingle b * genQuasiShuffle dia AU V +
              diaSingle dia a b * genQuasiShuffle dia U V := by
            rw [hAU, hBV, genQuasiShuffle_letterSingle_mul, ← hAU, ← hBV]
          have h_bc : genQuasiShuffle dia BV CW =
              letterSingle b * genQuasiShuffle dia V CW +
              letterSingle c * genQuasiShuffle dia BV W +
              diaSingle dia b c * genQuasiShuffle dia V W := by
            rw [hBV, hCW, genQuasiShuffle_letterSingle_mul, ← hBV, ← hCW]
          have hL_exp : genQuasiShuffle dia (genQuasiShuffle dia AU BV) CW =
              genQuasiShuffle dia (letterSingle a * genQuasiShuffle dia U BV) (letterSingle c * W) +
              genQuasiShuffle dia (letterSingle b * genQuasiShuffle dia AU V) (letterSingle c * W) +
              genQuasiShuffle dia (diaSingle dia a b * genQuasiShuffle dia U V)
                (letterSingle c * W) := by
            rw [h_ab, hCW]; simp only [map_add, LinearMap.add_apply]
          have hR_exp : genQuasiShuffle dia AU (genQuasiShuffle dia BV CW) =
              genQuasiShuffle dia (letterSingle a * U) (letterSingle b * genQuasiShuffle dia V CW) +
              genQuasiShuffle dia (letterSingle a * U) (letterSingle c * genQuasiShuffle dia BV W) +
              genQuasiShuffle dia (letterSingle a * U)
                (diaSingle dia b c * genQuasiShuffle dia V W) := by
            rw [h_bc, hAU]; simp only [map_add]
          rw [hu_eq, hv_eq, hw_eq]
          change genQuasiShuffle dia (genQuasiShuffleWord dia (FreeMonoid.ofList (a :: xs))
            (FreeMonoid.ofList (b :: ys))) CW = genQuasiShuffle dia AU
            (genQuasiShuffleWord dia (FreeMonoid.ofList (b :: ys)) (FreeMonoid.ofList (c :: zs)))
          rw [(by simp only [AU, BV, genQuasiShuffle_single_single, one_mul, one_smul] :
                genQuasiShuffleWord dia (FreeMonoid.ofList (a :: xs))
                  (FreeMonoid.ofList (b :: ys)) = genQuasiShuffle dia AU BV),
              (by simp only [BV, CW, genQuasiShuffle_single_single, one_mul, one_smul] :
                genQuasiShuffleWord dia (FreeMonoid.ofList (b :: ys))
                  (FreeMonoid.ofList (c :: zs)) = genQuasiShuffle dia BV CW),
              hL_exp, hR_exp,
              genQuasiShuffle_letterSingle_mul, genQuasiShuffle_letterSingle_mul,
              genQuasiShuffle_diaSingle_mul_left dia hfac hass a b c,
              genQuasiShuffle_letterSingle_mul, genQuasiShuffle_letterSingle_mul,
              genQuasiShuffle_diaSingle_mul_right dia hfac hass a b c]
          simp only [← hCW, ← hAU]
          have h258 :
              letterSingle c * genQuasiShuffle dia (letterSingle a * genQuasiShuffle dia U BV) W +
              letterSingle c * genQuasiShuffle dia (letterSingle b * genQuasiShuffle dia AU V) W +
              letterSingle c * genQuasiShuffle dia (diaSingle dia a b * genQuasiShuffle dia U V) W =
              letterSingle c * genQuasiShuffle dia AU (genQuasiShuffle dia BV W) := by
            simp only [← mul_add, ← map_add, ← LinearMap.add_apply, ← h_ab]
            exact congrArg (letterSingle c * ·) (ih3 (a :: xs) (b :: ys) zs (by simp))
          have hAssocAdd : ∀ p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ : WordAlgebra R L,
              (p₁ + p₂ + p₃) + (p₄ + p₅ + p₆) + (p₇ + p₈ + p₉) =
              (p₂ + p₅ + p₈) + p₁ + p₃ + p₄ + p₆ + p₇ + p₉ := fun _ _ _ _ _ _ _ _ _ => by abel
          rw [hAssocAdd, h258]; dsimp only [AU, BV, CW, U, V, W] at h_bc ⊢
          rw [ih3 xs (b :: ys) (c :: zs) (by simp), ih3 (a :: xs) ys (c :: zs) (by simp),
            ih3 xs ys (c :: zs) (by simp; omega), ih3 xs (b :: ys) zs (by simp; omega),
            ih3 (a :: xs) ys zs (by simp; omega), ih3 xs ys zs (by simp; omega),
            h_bc, map_add, map_add, mul_add, mul_add, ← mul_assoc, hass.1 a b c, mul_assoc]
          abel

/-- Associativity of the generalized quasi-shuffle product $\hat{\shuffle}$ on
$\mathcal{R}\langle L \rangle$ for any single-tail factorizable associative map $\diamond$. -/
theorem genQuasiShuffle_assoc (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hfac : IsFactorizableDia dia) (hass : IsAssocDia dia hfac) (x y z : WordAlgebra R L) :
    genQuasiShuffle dia (genQuasiShuffle dia x y) z =
      genQuasiShuffle dia x (genQuasiShuffle dia y z) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp | add _ _ hx₁ hx₂ => simp [hx₁, hx₂]
  | single u r =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp | add _ _ hy₁ hy₂ => simp [hy₁, hy₂]
    | single v s =>
      induction z using MonoidAlgebra.induction_linear with
      | zero => simp | add _ _ hz₁ hz₂ => simp only [map_add, hz₁, hz₂]
      | single w t =>
        simp only [genQuasiShuffle_single_single, (by ext; simp : MonoidAlgebra.single w t =
          t • wordSingle w), (by ext; simp : MonoidAlgebra.single u r = r • wordSingle u),
          map_smul, LinearMap.smul_apply, smul_smul]
        congr 1; · ring
        · exact genQuasiShuffleWord_assoc_aux dia hfac hass _ u v w le_rfl

/-- Commutative ring structure on $\mathcal{R}\langle L \rangle$ equipped with $\hat{\shuffle}$ for
any commutative, single-tail factorizable, associative map $\diamond$. -/
@[instance_reducible] noncomputable def genQuasiShuffleCommRing
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hass : IsAssocDia dia hfac) : CommRing (WordAlgebra R L) where
  toAddCommGroup := inferInstance; mul x y := genQuasiShuffle dia x y; one := 1
  mul_assoc := genQuasiShuffle_assoc dia hfac hass
  one_mul := genQuasiShuffle_one_left dia; mul_one := genQuasiShuffle_one_right dia
  left_distrib x y z := map_add (genQuasiShuffle dia x) y z
  right_distrib x y z := by
    change genQuasiShuffle dia (x + y) z = genQuasiShuffle dia x z + genQuasiShuffle dia y z; simp
  zero_mul x := by change genQuasiShuffle dia 0 x = 0; simp
  mul_zero x := map_zero (genQuasiShuffle dia x); mul_comm := genQuasiShuffle_comm dia hcomm
  npow := @npowRec _ ⟨1⟩ ⟨fun x y => genQuasiShuffle dia x y⟩
  npow_zero _ := rfl; npow_succ _ _ := rfl
  natCast n := (n : R) • (1 : WordAlgebra R L); natCast_zero := by simp
  natCast_succ n := by simp [add_smul]
  intCast n := (n : R) • (1 : WordAlgebra R L); intCast_ofNat n := by dsimp [Nat.cast]; simp
  intCast_negSucc n := by
    change (Int.negSucc n : R) • (1 : WordAlgebra R L) = -(((n + 1 : ℕ) : R) • 1)
    simp [Int.negSucc_eq, add_smul, neg_add_rev]

/-- Commutative $\mathcal{R}$-algebra structure on $\mathcal{R}\langle L \rangle$ equipped with
$\hat{\shuffle}$ for any commutative, single-tail factorizable, associative map $\diamond$. -/
@[instance_reducible] noncomputable def genQuasiShuffleAlgebra
    (dia : (L →₀ R) →ₗ[R] (L →₀ R) →ₗ[R] WordAlgebra R L)
    (hcomm : IsCommDia dia) (hfac : IsFactorizableDia dia)
    (hass : IsAssocDia dia hfac) :
    @Algebra R (WordAlgebra R L) _
      (genQuasiShuffleCommRing dia hcomm hfac hass).toSemiring :=
  @Algebra.ofModule R (WordAlgebra R L) _
    (genQuasiShuffleCommRing dia hcomm hfac hass).toSemiring inferInstance
    (fun r x y => by change genQuasiShuffle dia (r • x) y = r • genQuasiShuffle dia x y; simp)
    (fun r x y => by change genQuasiShuffle dia x (r • y) = r • genQuasiShuffle dia x y; simp)

end AssociativityAndAlgebra

end Papers.arxiv_2303_12386
