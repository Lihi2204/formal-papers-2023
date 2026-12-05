module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.LFunctions.ApproxFunctionalEq
public import Papers.arxiv_2303_08093.CharacterSums

/-!
# Definitions and Conjectural Hypotheses for $\theta_2$ (`arXiv:2303.08093v1`)

Shared definitions, smoothed arithmetic-progression remainder decompositions, and subconvexity
hypotheses for David Nguyen, *A note on $\theta_2$* (`arXiv:2303.08093v1`).

## Main declarations

- `Papers.arxiv_2303_08093.paperStaticWeight`: the $t$-independent cutoff weight
  $V_{\mathfrak{a}}(y)$ printed in equation (`eq:AFE2`, `main.tex:482`).
- `Papers.arxiv_2303_08093.conjectureLHStatic` / `conjectureLHPrimeStatic`: Conjecture 1
  (`conj:LH`, `main.tex:470-493`) with the $t$-independent weight $V_{\mathfrak{a}}(y)$.
- `Papers.arxiv_2303_08093.conjectureLH` / `conjectureLHPrime`: Conjecture 1 (`conj:LH`,
  `main.tex:470-493`) with the $t$-dependent approximate-functional-equation weight
  `DirichletCharacter.afeWeight a (1 / 2 + t * I) y` required by Lemma 10 and Section 5.
- `Papers.arxiv_2303_08093.smoothedDivisorSumAP`, `smoothedDivisorCoprimeSum`, `delta2w`:
  the smoothed divisor sum in an arithmetic progression, its coprime main term, and the
  non-principal character remainder $\Delta_{2,w}(X; p, a)$ (`eq:535`, `main.tex:1446-1478`).
- `Papers.arxiv_2303_08093.c2w`, `l2w`: even-character and odd-character truncated dual
  quantities $C_{2,w}(X; p, a)$ and $L_{2,w}(X; p, a)$ (`eq:chan`, `eq:le`, `main.tex:1563-1606`).

## Source correspondence

- Conjecture A (`conj:levelone`, `main.tex:421-447`): canonical
  `ArithmeticFunction.DivisorLevelOneConjecture` in
  `PaperLib.NumberTheory.LFunctions.ApproxFunctionalEq`.
- Conjecture 1 (`conj:LH`, `eq:newbeef`, `eq:AFE2`, `main.tex:470-493`): `paperStaticWeight`,
  `conjectureLHStatic`, `conjectureLHPrimeStatic`, `conjectureLH`, `conjectureLHPrime`.
- Section 4 (`eq:535`, `eq:chan`, `eq:le`, `main.tex:1445-1607`): `smoothedDivisorSumAP`,
  `smoothedDivisorCoprimeSum`, `delta2w`, `c2w`, `l2w`.

## Formalization Notes

- In Lemma 10 (`lem:2`, `eq:AFE`, `main.tex:1301-1312`) and Conjecture 1 (`eq:AFE2`,
  `main.tex:482`), the printed weight $V_{\mathfrak{a}}(y)$ specializes the Gamma-ratio argument
  to $s = 1/2$ ($t = 0$); for general $s = 1/2 + it$ with $t \neq 0$, the approximate functional
  equation of $L(1 - s, \chi_1) L(s, \overline{\chi_1})$ uses `DirichletCharacter.afeWeight a s y`.
  Both `conjectureLHStatic` (literal printed formula) and `conjectureLH` ($t$-dependent AFE weight)
  are defined here so Lemma 10's counterexample and repaired Section 5--6 theorems can both be
  stated transparently.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex MeasureTheory

/-- The $t$-independent cutoff weight $V_{\mathfrak{a}}(y)$ printed in equation (`eq:AFE2`,
`main.tex:482`), equal to `DirichletCharacter.afeWeight a (1 / 2) y`. -/
noncomputable def paperStaticWeight (a : ℕ) (y : ℝ) : ℂ :=
  DirichletCharacter.afeWeight a (1 / 2 : ℂ) y

theorem paperStaticWeight_def (a : ℕ) (y : ℝ) :
    paperStaticWeight a y = DirichletCharacter.afeWeight a (1 / 2 : ℂ) y := by
  rfl

/-- Bilinear exponential sum on the critical line $s = 1/2 + it$ weighted by a general cutoff
kernel $V : \mathbb{R} \to \mathbb{C}$, appearing in Conjecture 1 (`eq:newbeef`, `main.tex:473`). -/
noncomputable def twistedBilinearSum (q : ℕ) [NeZero q] (A : ZMod q) (t : ℝ)
    (V : ℝ → ℂ) : ℂ :=
  let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  ∑' mn : ℕ × ℕ,
    if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) q then (0 : ℂ)
    else
      ZMod.stdAddChar (A * (mn.1 : ZMod q) * ((mn.2 : ZMod q))⁻¹) /
        ((mn.1 : ℂ) ^ s * (mn.2 : ℂ) ^ (1 - s)) *
        V (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ))

theorem twistedBilinearSum_def (q : ℕ) [NeZero q] (A : ZMod q) (t : ℝ) (V : ℝ → ℂ) :
    twistedBilinearSum q A t V =
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
      ∑' mn : ℕ × ℕ,
        if mn.1 = 0 ∨ mn.2 = 0 ∨ ¬ Nat.Coprime (mn.1 * mn.2) q then (0 : ℂ)
        else
          ZMod.stdAddChar (A * (mn.1 : ZMod q) * ((mn.2 : ZMod q))⁻¹) /
            ((mn.1 : ℂ) ^ s * (mn.2 : ℂ) ^ (1 - s)) *
            V (((mn.1 : ℝ) * (mn.2 : ℝ)) / (q : ℝ)) := by
  rfl

/-- Conjecture 1 (`conj:LH`, `main.tex:470-493`) stated literally with the $t$-independent weight
`paperStaticWeight a` across all moduli $q \ge 1$. -/
def conjectureLHStatic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (A : ZMod q), IsUnit A →
      ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
        ‖twistedBilinearSum q A t (paperStaticWeight a)‖ ≤
          C * (q : ℝ) ^ ε * (1 + |t|) ^ ε

theorem conjectureLHStatic_iff :
    conjectureLHStatic ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q] (A : ZMod q), IsUnit A →
          ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
            ‖twistedBilinearSum q A t (paperStaticWeight a)‖ ≤
              C * (q : ℝ) ^ ε * (1 + |t|) ^ ε := by
  rfl

/-- Prime-modulus restriction of `conjectureLHStatic` (`main.tex:497`). -/
def conjectureLHPrimeStatic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : ZMod p), IsUnit A →
      ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
        ‖twistedBilinearSum p A t (paperStaticWeight a)‖ ≤
          C * (p : ℝ) ^ ε * (1 + |t|) ^ ε

theorem conjectureLHPrimeStatic_iff :
    conjectureLHPrimeStatic ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (p : ℕ) [Fact p.Prime] (A : ZMod p), IsUnit A →
          ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
            ‖twistedBilinearSum p A t (paperStaticWeight a)‖ ≤
              C * (p : ℝ) ^ ε * (1 + |t|) ^ ε := by
  rfl

/-- Conjecture 1 (`conj:LH`, `main.tex:470-493`) with the true $t$-dependent approximate
functional equation weight `DirichletCharacter.afeWeight a (1 / 2 + t * I)` across all $q \ge 1$. -/
def conjectureLH : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (q : ℕ) [NeZero q] (A : ZMod q), IsUnit A →
      ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
        ‖twistedBilinearSum q A t
            (DirichletCharacter.afeWeight a ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * (q : ℝ) ^ ε * (1 + |t|) ^ ε

theorem conjectureLH_iff :
    conjectureLH ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (q : ℕ) [NeZero q] (A : ZMod q), IsUnit A →
          ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
            ‖twistedBilinearSum q A t
                (DirichletCharacter.afeWeight a ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
              C * (q : ℝ) ^ ε * (1 + |t|) ^ ε := by
  rfl

/-- Prime-modulus restriction of `conjectureLH` (`main.tex:497, 1904`), used in Proposition 1 and
Theorem 2. -/
def conjectureLHPrime : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (p : ℕ) [Fact p.Prime] (A : ZMod p), IsUnit A →
      ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
        ‖twistedBilinearSum p A t
            (DirichletCharacter.afeWeight a ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
          C * (p : ℝ) ^ ε * (1 + |t|) ^ ε

theorem conjectureLHPrime_iff :
    conjectureLHPrime ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (p : ℕ) [Fact p.Prime] (A : ZMod p), IsUnit A →
          ∀ (t : ℝ) (a : ℕ), a ≤ 1 →
            ‖twistedBilinearSum p A t
                (DirichletCharacter.afeWeight a ((1 / 2 : ℂ) + (t : ℂ) * Complex.I))‖ ≤
              C * (p : ℝ) ^ ε * (1 + |t|) ^ ε := by
  rfl

/-- `conjectureLH` implies its prime-modulus specialization `conjectureLHPrime`. -/
theorem conjectureLHPrime_of_conjectureLH (h : conjectureLH) : conjectureLHPrime := by
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := h ε hε
  exact ⟨C, hC, fun p _ A hA t a ha ↦ hbd p A hA t a ha⟩

/-- `conjectureLHStatic` implies its prime-modulus specialization `conjectureLHPrimeStatic`. -/
theorem conjectureLHPrimeStatic_of_conjectureLHStatic (h : conjectureLHStatic) :
    conjectureLHPrimeStatic := by
  intro ε hε
  obtain ⟨C, hC, hbd⟩ := h ε hε
  exact ⟨C, hC, fun p _ A hA t a ha ↦ hbd p A hA t a ha⟩

/-- Smoothed sum of $\tau_2(n) W(n / X)$ over $n \equiv a \pmod{q}$ (`eq:tau2`, `main.tex:455`). -/
noncomputable def smoothedDivisorSumAP (W : ℝ → ℂ) (X : ℝ) (q a : ℕ) : ℂ :=
  ∑' n : ℕ, if (n : ZMod q) = (a : ZMod q) then
    (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0

theorem smoothedDivisorSumAP_def (W : ℝ → ℂ) (X : ℝ) (q a : ℕ) :
    smoothedDivisorSumAP W X q a =
      ∑' n : ℕ, if (n : ZMod q) = (a : ZMod q) then
        (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0 := by
  rfl

/-- Smoothed sum of $\tau_2(n) W(n / X)$ over $(n, q) = 1$ (`eq:tau2`, `main.tex:459`). -/
noncomputable def smoothedDivisorCoprimeSum (W : ℝ → ℂ) (X : ℝ) (q : ℕ) : ℂ :=
  ∑' n : ℕ, if Nat.Coprime n q then
    (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0

theorem smoothedDivisorCoprimeSum_def (W : ℝ → ℂ) (X : ℝ) (q : ℕ) :
    smoothedDivisorCoprimeSum W X q =
      ∑' n : ℕ, if Nat.Coprime n q then
        (n.divisors.card : ℂ) * W ((n : ℝ) / X) else 0 := by
  rfl

/-- Non-principal character remainder $\Delta_{2,w}(X; p, a)$ (`main.tex:1461-1478`). -/
noncomputable def delta2w (W : ℝ → ℂ) (X : ℝ) (p : ℕ) (a : ZMod p) : ℂ :=
  ((p : ℂ) - 1)⁻¹ *
    ∑ χ ∈ primChars p, χ a *
      ∑' n : ℕ, (n.divisors.card : ℂ) * starRingEnd ℂ (χ n) * W ((n : ℝ) / X)

theorem delta2w_def (W : ℝ → ℂ) (X : ℝ) (p : ℕ) (a : ZMod p) :
    delta2w W X p a =
      ((p : ℂ) - 1)⁻¹ *
        ∑ χ ∈ primChars p, χ a *
          ∑' n : ℕ, (n.divisors.card : ℂ) * starRingEnd ℂ (χ n) * W ((n : ℝ) / X) := by
  rfl

/-- Even-character truncated dual term $C_{2,w}(X; p, a)$ (`eq:chan`, `main.tex:1563-1583`) at
vertical line $\sigma = 1 + \varepsilon$. -/
noncomputable def c2w (W : ℝ → ℂ) (ε X : ℝ) (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ((p : ℂ) - 1)⁻¹ * (X : ℂ) *
    ∑ n ∈ Finset.Ico 1 p,
      (n.divisors.card : ℂ) *
        (∑ χ ∈ evenPrimChars p,
          χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ t : ℝ,
            let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
            ((n : ℝ) * X : ℂ) ^ (-s) * mellin W (1 - s) *
              ((Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
                (Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2))) ^ 2)

theorem c2w_def (W : ℝ → ℂ) (ε X : ℝ) (p : ℕ) [NeZero p] (a : ZMod p) :
    c2w W ε X p a =
      ((p : ℂ) - 1)⁻¹ * (X : ℂ) *
        ∑ n ∈ Finset.Ico 1 p,
          (n.divisors.card : ℂ) *
            (∑ χ ∈ evenPrimChars p,
              χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ t : ℝ,
                let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
                ((n : ℝ) * X : ℂ) ^ (-s) * mellin W (1 - s) *
                  ((Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
                    (Complex.Gamma (s / 2) / Complex.Gamma ((1 - s) / 2))) ^ 2) := by
  rfl

/-- Odd-character truncated dual term $L_{2,w}(X; p, a)$ (`eq:le`, `main.tex:1586-1606`) at
vertical line $\sigma = 1 + \varepsilon$. -/
noncomputable def l2w (W : ℝ → ℂ) (ε X : ℝ) (p : ℕ) [NeZero p] (a : ZMod p) : ℂ :=
  ((p : ℂ) - 1)⁻¹ * (X : ℂ) *
    ∑ n ∈ Finset.Ico 1 p,
      (n.divisors.card : ℂ) *
        (∑ χ ∈ oddPrimChars p,
          χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
        ((2 * Real.pi : ℂ)⁻¹ *
          ∫ t : ℝ,
            let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
            ((n : ℝ) * X : ℂ) ^ (-s) * mellin W (1 - s) *
              (Complex.I * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
                (Complex.Gamma ((s + 1) / 2) / Complex.Gamma ((2 - s) / 2))) ^ 2)

theorem l2w_def (W : ℝ → ℂ) (ε X : ℝ) (p : ℕ) [NeZero p] (a : ZMod p) :
    l2w W ε X p a =
      ((p : ℂ) - 1)⁻¹ * (X : ℂ) *
        ∑ n ∈ Finset.Ico 1 p,
          (n.divisors.card : ℂ) *
            (∑ χ ∈ oddPrimChars p,
              χ (a * (n : ZMod p)) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2) *
            ((2 * Real.pi : ℂ)⁻¹ *
              ∫ t : ℝ,
                let s : ℂ := ((1 + ε : ℝ) : ℂ) + (t : ℂ) * Complex.I
                ((n : ℝ) * X : ℂ) ^ (-s) * mellin W (1 - s) *
                  (Complex.I * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (p : ℂ) ^ (s - 1) *
                    (Complex.Gamma ((s + 1) / 2) / Complex.Gamma ((2 - s) / 2))) ^ 2) := by
  rfl

end Papers.arxiv_2303_08093
