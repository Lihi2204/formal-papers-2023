module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14141.ChatterjeeDhillon

/-!
# Theorem 2.2, Part 2: Arithmetic Conditions and Analytic Subgroup Characterization

This module defines the literal and repaired arithmetic predicates for **Theorem 2.2, Part 2**
(`\label{part 5}`, `main.tex:102-110`, citing Chatterjee–Dhillon 2020) and proves the analytic
characterization `linearIndependent_rat_cyclotomicLogVal2_iff_allPrimeComplementsGenerated`: for
every odd integer $q \ge 3$, the set $L_2(q) = \{\log(2\sin(a\pi/q)) : 1 < a \le (q-1)/2,\
\gcd(a,q) = 1\}$ is $\mathbb{Q}$-linearly independent if and only if for every maximal prime-power
factor $p^a \parallel q$ with complement $d = q / p^a$, the subgroup $\langle -1, p \rangle$
generates the entire unit group $(\mathbb{Z}/d\mathbb{Z})^{\times}$.

## Main declarations

- `Papers.arxiv_2304_14141.ChatterjeeDhillonCondI_Literal`
- `Papers.arxiv_2304_14141.ChatterjeeDhillonCondII_Literal`
- `Papers.arxiv_2304_14141.ChatterjeeDhillonPart2LiteralCond`
- `Papers.arxiv_2304_14141.ChatterjeeDhillonCondI_Repaired`
- `Papers.arxiv_2304_14141.ChatterjeeDhillonCondII_Repaired`
- `Papers.arxiv_2304_14141.ChatterjeeDhillonPart2RepairedCond`
- `Papers.arxiv_2304_14141.AllPrimeComplementsGenerated`
- `linearIndependent_rat_cyclotomicLogVal2_iff_allPrimeComplementsGenerated`

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`), lines 102–110
  (Theorem 2.2, Part 2).
-/

public section

open scoped BigOperators
open PaperLib

namespace Papers.arxiv_2304_14141

/-! ### 1. Literal and Repaired Arithmetic Conditions for Theorem 2.2, Part 2 -/

section Conditions

/-- Literal Condition **(I)** of Theorem 2.2, Part 2 (`main.tex:104-106`):
$q = p_1^{a_1} p_2^{a_2}$ for distinct odd primes $p_1, p_2$ with $a_1, a_2 \ge 1$, where in case
(Ia) ($p_1 \equiv p_2 \equiv 3 \pmod{4}$) the paper literally writes that both $p_1 \bmod p_2^{a_2}$
and $p_2 \bmod p_1^{a_1}$ are semi-primitive roots. -/
def ChatterjeeDhillonCondI_Literal (q : ℕ) : Prop :=
  ∃ p₁ p₂ a₁ a₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ a₁ ∧ 1 ≤ a₂ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ ∧
    ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
        ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₂ ^ a₂) ∧
        ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁)) ∨
     (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
        IsPrimitiveRootMod p₂ (p₁ ^ a₁)))

lemma chatterjeeDhillonCondI_Literal_def (q : ℕ) :
    ChatterjeeDhillonCondI_Literal q ↔
      ∃ p₁ p₂ a₁ a₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ a₁ ∧ 1 ≤ a₂ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ ∧
        ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
            ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₂ ^ a₂) ∧
            ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁)) ∨
         (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
            IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
            IsPrimitiveRootMod p₂ (p₁ ^ a₁))) :=
  Iff.rfl

/-- Literal Condition **(II)** of Theorem 2.2, Part 2 (`main.tex:107-108`):
$q = p_1^{a_1} p_2^{a_2} p_3^{a_3}$ with $p_i \equiv 3 \pmod{4}$ distinct primes,
$(p_i - 1)/2$ pairwise coprime, and the cyclic primitive / semi-primitive root conditions (IIa). -/
def ChatterjeeDhillonCondII_Literal (q : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ a₁ a₂ a₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
    p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
    1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ ∧
    ((p₁ - 1) / 2).Coprime ((p₂ - 1) / 2) ∧
    ((p₂ - 1) / 2).Coprime ((p₃ - 1) / 2) ∧
    ((p₁ - 1) / 2).Coprime ((p₃ - 1) / 2) ∧
    IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
    IsPrimitiveRootMod p₂ (p₃ ^ a₃) ∧
    IsPrimitiveRootMod p₃ (p₁ ^ a₁) ∧
    ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₃ ^ a₃) ∧
    ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁) ∧
    ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₂ ^ a₂)

lemma chatterjeeDhillonCondII_Literal_def (q : ℕ) :
    ChatterjeeDhillonCondII_Literal q ↔
      ∃ p₁ p₂ p₃ a₁ a₂ a₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
        1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ ∧
        ((p₁ - 1) / 2).Coprime ((p₂ - 1) / 2) ∧
        ((p₂ - 1) / 2).Coprime ((p₃ - 1) / 2) ∧
        ((p₁ - 1) / 2).Coprime ((p₃ - 1) / 2) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
        IsPrimitiveRootMod p₂ (p₃ ^ a₃) ∧
        IsPrimitiveRootMod p₃ (p₁ ^ a₁) ∧
        ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₃ ^ a₃) ∧
        ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁) ∧
        ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₂ ^ a₂) :=
  Iff.rfl

/-- Combined literal condition of Theorem 2.2, Part 2 (`main.tex:104-108`). -/
def ChatterjeeDhillonPart2LiteralCond (q : ℕ) : Prop :=
  ChatterjeeDhillonCondI_Literal q ∨ ChatterjeeDhillonCondII_Literal q

lemma chatterjeeDhillonPart2LiteralCond_def (q : ℕ) :
    ChatterjeeDhillonPart2LiteralCond q ↔
      ChatterjeeDhillonCondI_Literal q ∨ ChatterjeeDhillonCondII_Literal q :=
  Iff.rfl

/-- Repaired Condition **(I)** of Theorem 2.2, Part 2: when $p_1 \equiv p_2 \equiv 3 \pmod{4}$,
one of $p_1 \bmod p_2^{a_2}$ and $p_2 \bmod p_1^{a_1}$ is a primitive root and the other is a
semi-primitive root; otherwise both are primitive roots. -/
def ChatterjeeDhillonCondI_Repaired (q : ℕ) : Prop :=
  ∃ p₁ p₂ a₁ a₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
    1 ≤ a₁ ∧ 1 ≤ a₂ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ ∧
    ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
        ((IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
            ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁)) ∨
         (ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₂ ^ a₂) ∧
            IsPrimitiveRootMod p₂ (p₁ ^ a₁)))) ∨
     (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
        IsPrimitiveRootMod p₂ (p₁ ^ a₁)))

lemma chatterjeeDhillonCondI_Repaired_def (q : ℕ) :
    ChatterjeeDhillonCondI_Repaired q ↔
      ∃ p₁ p₂ a₁ a₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ 2 ∧ p₂ ≠ 2 ∧ p₁ ≠ p₂ ∧
        1 ≤ a₁ ∧ 1 ≤ a₂ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ ∧
        ((p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧
            ((IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
                ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁)) ∨
             (ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₂ ^ a₂) ∧
                IsPrimitiveRootMod p₂ (p₁ ^ a₁)))) ∨
         (¬ (p₁ % 4 = 3 ∧ p₂ % 4 = 3) ∧
            IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
            IsPrimitiveRootMod p₂ (p₁ ^ a₁))) :=
  Iff.rfl

/-- Repaired Condition **(II)** of Theorem 2.2, Part 2: the three half-totients
$\varphi(p_i^{a_i}) / 2$ ($1 \le i \le 3$) are pairwise coprime, together with the cyclic
primitive / semi-primitive root condition (IIa). -/
def ChatterjeeDhillonCondII_Repaired (q : ℕ) : Prop :=
  ∃ p₁ p₂ p₃ a₁ a₂ a₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
    p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
    p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
    1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ ∧
    ((p₁ ^ a₁).totient / 2).Coprime ((p₂ ^ a₂).totient / 2) ∧
    ((p₂ ^ a₂).totient / 2).Coprime ((p₃ ^ a₃).totient / 2) ∧
    ((p₁ ^ a₁).totient / 2).Coprime ((p₃ ^ a₃).totient / 2) ∧
    IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
    IsPrimitiveRootMod p₂ (p₃ ^ a₃) ∧
    IsPrimitiveRootMod p₃ (p₁ ^ a₁) ∧
    ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₃ ^ a₃) ∧
    ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁) ∧
    ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₂ ^ a₂)

lemma chatterjeeDhillonCondII_Repaired_def (q : ℕ) :
    ChatterjeeDhillonCondII_Repaired q ↔
      ∃ p₁ p₂ p₃ a₁ a₂ a₃ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧
        p₁ ≠ p₂ ∧ p₂ ≠ p₃ ∧ p₁ ≠ p₃ ∧
        p₁ % 4 = 3 ∧ p₂ % 4 = 3 ∧ p₃ % 4 = 3 ∧
        1 ≤ a₁ ∧ 1 ≤ a₂ ∧ 1 ≤ a₃ ∧ q = p₁ ^ a₁ * p₂ ^ a₂ * p₃ ^ a₃ ∧
        ((p₁ ^ a₁).totient / 2).Coprime ((p₂ ^ a₂).totient / 2) ∧
        ((p₂ ^ a₂).totient / 2).Coprime ((p₃ ^ a₃).totient / 2) ∧
        ((p₁ ^ a₁).totient / 2).Coprime ((p₃ ^ a₃).totient / 2) ∧
        IsPrimitiveRootMod p₁ (p₂ ^ a₂) ∧
        IsPrimitiveRootMod p₂ (p₃ ^ a₃) ∧
        IsPrimitiveRootMod p₃ (p₁ ^ a₁) ∧
        ZMod.IsSemiPrimitiveRootMod (p₁ : ℤ) (p₃ ^ a₃) ∧
        ZMod.IsSemiPrimitiveRootMod (p₂ : ℤ) (p₁ ^ a₁) ∧
        ZMod.IsSemiPrimitiveRootMod (p₃ : ℤ) (p₂ ^ a₂) :=
  Iff.rfl

/-- Combined repaired arithmetic condition of Theorem 2.2, Part 2. -/
def ChatterjeeDhillonPart2RepairedCond (q : ℕ) : Prop :=
  ChatterjeeDhillonCondI_Repaired q ∨ ChatterjeeDhillonCondII_Repaired q

lemma chatterjeeDhillonPart2RepairedCond_def (q : ℕ) :
    ChatterjeeDhillonPart2RepairedCond q ↔
      ChatterjeeDhillonCondI_Repaired q ∨ ChatterjeeDhillonCondII_Repaired q :=
  Iff.rfl

/-- Structural subgroup-generation criterion equivalent to $\mathbb{Q}$-linear independence of
$L_2(q)$: for every maximal prime-power factor $p^a \parallel q$ with complement $d = q / p^a$, the
elements $-1$ and $p$ generate all of $(\mathbb{Z}/d\mathbb{Z})^{\times}$. -/
def AllPrimeComplementsGenerated (q : ℕ) : Prop :=
  ∀ (p a d : ℕ), p.Prime → 1 ≤ a → (hcop : d.Coprime p) → q = d * p ^ a →
    Subgroup.closure ({(-1 : (ZMod d)ˣ), ZMod.unitOfCoprime p hcop.symm} : Set (ZMod d)ˣ) = ⊤

lemma allPrimeComplementsGenerated_def (q : ℕ) :
    AllPrimeComplementsGenerated q ↔
      ∀ (p a d : ℕ), p.Prime → 1 ≤ a → (hcop : d.Coprime p) → q = d * p ^ a →
        Subgroup.closure
          ({(-1 : (ZMod d)ˣ), ZMod.unitOfCoprime p hcop.symm} : Set (ZMod d)ˣ) = ⊤ :=
  Iff.rfl

end Conditions

/-! ### 2. Analytic Equivalence: $L_2(q)$ Independence iff `AllPrimeComplementsGenerated q` -/

section AnalyticCharacterization

private lemma cyclotomicLogIndices2_subset_1 (q : ℕ) :
    cyclotomicLogIndices2 q ⊆ cyclotomicLogIndices1 q := by
  intro x hx
  rw [mem_cyclotomicLogIndices2_iff] at hx
  rw [mem_cyclotomicLogIndices1_iff]
  exact ⟨⟨by omega, hx.1.2⟩, hx.2⟩

private lemma sum_log_norm_changeLevel_ne_zero {f : ℕ} [NeZero f] (hf : 1 < f)
    {ψ₀ : DirichletCharacter ℂ f} (hprim : ψ₀.IsPrimitive) (heven : ψ₀.Even) (hne : ψ₀ ≠ 1) :
    ∀ N : ℕ, [NeZero N] → f ∣ N →
      (∀ p : ℕ, p.Prime → p ∣ N → ¬ p ∣ f → ψ₀ (p : ZMod f) ≠ 1) →
      ∑ u : (ZMod N)ˣ, ψ₀⁻¹ ((u : ZMod N).val : ZMod f) *
        ((Real.log ‖1 - unitExp N u‖ : ℝ) : ℂ) ≠ 0 := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro hN hfd havoid
    by_cases hex : ∃ p : ℕ, p.Prime ∧ p ∣ N ∧ ¬ p ∣ f
    · rcases hex with ⟨p, hp, hpN, hpf⟩
      have hN_ne : N ≠ 0 := NeZero.ne N
      let m : ℕ := N.factorization p
      have hm : 1 ≤ m := (hp.dvd_iff_one_le_factorization hN_ne).mp hpN
      let d : ℕ := N / p ^ m
      have hd_mul : d * p ^ m = N := Nat.div_mul_cancel (Nat.ordProj_dvd N p)
      have hcop : d.Coprime p := (Nat.coprime_ordCompl hp hN_ne).symm
      have hf_dvd_d : f ∣ d := by
        have hcop_fp : f.Coprime (p ^ m) := (hp.coprime_iff_not_dvd.mpr hpf).symm.pow_right m
        exact hcop_fp.dvd_of_dvd_mul_right (hd_mul.symm ▸ hfd)
      have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hd_mul; omega
      have hd_gt1 : 1 < d := lt_of_lt_of_le hf (Nat.le_of_dvd hd_pos hf_dvd_d)
      have hd_lt : d < N := by
        rw [← hd_mul]
        exact lt_mul_of_one_lt_right hd_pos (one_lt_pow₀ hp.one_lt (by omega))
      have : NeZero d := ⟨by omega⟩
      have hfactor : ∀ (M : ℕ) [NeZero M], M = d * p ^ m →
          ∑ u : (ZMod M)ˣ, ψ₀⁻¹ ((u : ZMod M).val : ZMod f) *
            ((Real.log ‖1 - unitExp M u‖ : ℝ) : ℂ) =
          (1 - ψ₀⁻¹ (p : ZMod f)) *
            ∑ b : (ZMod d)ˣ, ψ₀⁻¹ ((b : ZMod d).val : ZMod f) *
              ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) := by
        rintro _ _ rfl
        let χ : DirichletCharacter ℂ d := DirichletCharacter.changeLevel hf_dvd_d ψ₀⁻¹
        have hχ_nat (x : ℕ) (hx : x.Coprime d) : χ (x : ZMod d) = ψ₀⁻¹ (x : ZMod f) := by
          dsimp only [χ]
          have hcop_z : IsCoprime (x : ℤ) (d : ℕ) := Nat.isCoprime_iff_coprime.mpr hx
          simpa only [Int.cast_natCast] using
            DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ₀⁻¹ hf_dvd_d hcop_z
        have hstep := sum_weighted_log_norm_mul_prime_pow hd_gt1 hp hm hcop χ
        have hlhs : ∑ u : (ZMod (d * p ^ m))ˣ,
            ψ₀⁻¹ ((u : ZMod (d * p ^ m)).val : ZMod f) *
              ((Real.log ‖1 - unitExp (d * p ^ m) u‖ : ℝ) : ℂ) =
            ∑ u : (ZMod (d * p ^ m))ˣ,
              χ ((u : ZMod (d * p ^ m)).val : ZMod d) *
                ((Real.log ‖1 - unitExp (d * p ^ m) u‖ : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun u _ ↦ by
            have hu_d : (u : ZMod (d * p ^ m)).val.Coprime d :=
              (Nat.coprime_mul_iff_right.mp (ZMod.val_coe_unit_coprime u)).1
            rw [hχ_nat _ hu_d]
        have hrhs : ∑ b : (ZMod d)ˣ,
            χ (b : ZMod d) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) =
            ∑ b : (ZMod d)ˣ,
              ψ₀⁻¹ ((b : ZMod d).val : ZMod f) * ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) :=
          Finset.sum_congr rfl fun b _ ↦ by
            congr 1
            conv_lhs => rw [← ZMod.natCast_zmod_val (b : ZMod d)]
            exact hχ_nat (b : ZMod d).val (ZMod.val_coe_unit_coprime b)
        rw [hlhs, hstep, hrhs, hχ_nat p hcop.symm]
      rw [hfactor N hd_mul.symm]
      refine mul_ne_zero ?_ ?_
      · rw [sub_ne_zero]
        intro h1
        have hp_ne1 := havoid p hp hpN hpf
        rw [MulChar.inv_apply_eq_inv'] at h1
        have : ψ₀ (p : ZMod f) = 1 := by
          have := congrArg Inv.inv h1.symm
          simpa [inv_inv] using this
        exact hp_ne1 this
      · refine ih d hd_lt hf_dvd_d fun r hr hrd hrf ↦ ?_
        exact havoid r hr (hd_mul ▸ dvd_mul_of_dvd_left hrd _) hrf
    · push Not at hex
      have hN_pos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
      rcases hfd with ⟨r, rfl⟩
      have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 ↦ by rw [hr0, mul_zero] at hN_pos; omega
      have hcop_iff (x : ℕ) : x.Coprime (f * r) ↔ x.Coprime f := by
        constructor
        · exact fun h ↦ (Nat.coprime_mul_iff_right.mp h).1
        · intro hxf
          rw [Nat.coprime_mul_iff_right]
          refine ⟨hxf, ?_⟩
          by_contra hxr
          obtain ⟨p, hp, hpx, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hxr
          have hpf : p ∣ f := hex p hp (dvd_mul_of_dvd_right hpr f)
          exact hp.not_dvd_one (hxf ▸ Nat.dvd_gcd hpx hpf)
      let term (x : ℕ) : ℂ := ψ₀⁻¹ (x : ZMod f) *
        ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
          (x : ℂ) / ((f * r : ℕ) : ℂ))‖ : ℝ) : ℂ)
      have hlhs : ∑ u : (ZMod (f * r))ˣ, ψ₀⁻¹ ((u : ZMod (f * r)).val : ZMod f) *
          ((Real.log ‖1 - unitExp (f * r) u‖ : ℝ) : ℂ) =
          ∑ x ∈ (Finset.range (f * r)).filter (fun x ↦ x.Coprime f), term x := by
        rw [show (Finset.range (f * r)).filter (fun x ↦ x.Coprime f) =
            (Finset.range (f * r)).filter (fun x ↦ x.Coprime (f * r)) by
          ext x; simp only [Finset.mem_filter, hcop_iff]]
        rw [← sum_units_eq_range_filter_coprime term]
        refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [term]; rw [unitExp_eq_div]
      rw [hlhs, sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hf hr1 (fun z ↦ ψ₀⁻¹ z)]
      exact sum_log_norm_ne_zero_of_even_isPrimitive hprim heven hne

private lemma linearIndependent_rat_cyclotomicLogVal2_of_allPrimeComplementsGenerated {q : ℕ}
    (hq : 3 ≤ q) (hodd : Odd q) (hgen : AllPrimeComplementsGenerated q) :
    LinearIndependent ℚ (fun a : cyclotomicLogIndices2 q ↦ cyclotomicLogVal q a.1) := by
  have : NeZero q := ⟨by omega⟩
  rw [Fintype.linearIndependent_iff]
  intro c₀ hc₀ a
  let c : (ZMod q)ˣ → ℚ := fun u ↦
    if h2 : (unitToLogIndex1 hq hodd u).1 ∈ cyclotomicLogIndices2 q then
      c₀ ⟨(unitToLogIndex1 hq hodd u).1, h2⟩
    else 0
  have hc_even (v : (ZMod q)ˣ) : c (-v) = c v := by
    dsimp only [c]; rw [unitToLogIndex1_neg]
  have hc_one : c 1 = 0 := by
    dsimp only [c]
    have h1 : (unitToLogIndex1 hq hodd 1).1 = 1 := by
      have h1mem : (1 : ℕ) ∈ cyclotomicLogIndices1 q := one_mem_cyclotomicLogIndices1 hq
      have hlog : logIndex1ToUnit (⟨1, h1mem⟩ : cyclotomicLogIndices1 q) = 1 := by
        apply Units.ext
        rw [logIndex1ToUnit_def, ZMod.coe_unitOfCoprime, Nat.cast_one, Units.val_one]
      have h := congrArg Subtype.val (unitToLogIndex1_logIndex1ToUnit hq hodd ⟨1, h1mem⟩)
      rwa [hlog] at h
    rw [h1]
    have hnot : (1 : ℕ) ∉ cyclotomicLogIndices2 q := by
      rw [mem_cyclotomicLogIndices2_iff]; omega
    rw [dite_eq_right_of_eq_false (eq_false hnot)]
  have hc_sum : ∑ v : (ZMod q)ˣ, (c v : ℝ) * Real.log ‖1 - unitExp q v‖ = 0 := by
    let g : cyclotomicLogIndices1 q → ℝ := fun b ↦
      if h2 : b.1 ∈ cyclotomicLogIndices2 q then (c₀ ⟨b.1, h2⟩ : ℝ) * cyclotomicLogVal q b.1
      else 0
    have hterm (v : (ZMod q)ˣ) :
        (c v : ℝ) * Real.log ‖1 - unitExp q v‖ = g (unitToLogIndex1 hq hodd v) := by
      rw [log_norm_one_sub_unitExp_eq_cyclotomicLogVal hq hodd v]
      dsimp only [c, g]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_units_eq_two_mul_sum_cyclotomicLogIndices1 hq hodd g]
    have hg_sum : ∑ b : cyclotomicLogIndices1 q, g b =
        ∑ b : cyclotomicLogIndices2 q, (c₀ b : ℝ) * cyclotomicLogVal q b.1 := by
      let f1 (x : ℕ) : ℝ :=
        if hx : x ∈ cyclotomicLogIndices2 q then (c₀ ⟨x, hx⟩ : ℝ) * cyclotomicLogVal q x else 0
      have h1 : ∑ b : cyclotomicLogIndices1 q, g b = ∑ x ∈ cyclotomicLogIndices1 q, f1 x := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_attach (cyclotomicLogIndices1 q) f1
      have h2 : ∑ b : cyclotomicLogIndices2 q, (c₀ b : ℝ) * cyclotomicLogVal q b.1 =
          ∑ x ∈ cyclotomicLogIndices2 q, f1 x := by
        rw [Finset.univ_eq_attach, ← Finset.sum_attach (cyclotomicLogIndices2 q) f1]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        dsimp only [f1]; rw [dite_eq_left_of_eq_true (eq_true b.2)]
      rw [h1, h2]
      refine (Finset.sum_subset (cyclotomicLogIndices2_subset_1 q) fun x _ hx2 ↦ ?_).symm
      dsimp only [f1]; rw [dite_eq_right_of_eq_false (eq_false hx2)]
    rw [hg_sum]
    have hc₀_r : ∑ b : cyclotomicLogIndices2 q, (c₀ b : ℝ) * cyclotomicLogVal q b.1 = 0 := by
      simpa [Rat.smul_def] using hc₀
    rw [hc₀_r, mul_zero]
  have hchar : ∀ ψ : DirichletCharacter ℂ q, ψ.Even → ψ ≠ 1 →
      ∑ u : (ZMod q)ˣ, ψ⁻¹ (u : ZMod q) * ((Real.log ‖1 - unitExp q u‖ : ℝ) : ℂ) ≠ 0 := by
    intro ψ hψ_ev hψ_ne
    set f : ℕ := ψ.conductor
    have : NeZero f := ⟨ψ.conductor_ne_zero⟩
    have hf_dvd : f ∣ q := ψ.conductor_dvd_level
    have hf_gt1 : 1 < f := by
      have hf_ne0 : f ≠ 0 := ψ.conductor_ne_zero
      have hf_ne1 : f ≠ 1 := fun hf1 ↦
        hψ_ne (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hf1)
      omega
    have hψ0_prim : ψ.primitiveCharacter.IsPrimitive := ψ.primitiveCharacter_isPrimitive
    have hψ0_even : ψ.primitiveCharacter.Even := by
      rw [DirichletCharacter.Even]
      have hcop : IsCoprime (-1 : ℤ) (q : ℕ) := isCoprime_one_left.neg_left
      have heq := ψ.primitiveCharacter_apply_of_isCoprime hcop
      simp only [Int.cast_neg, Int.cast_one] at heq; exact heq.trans hψ_ev
    have hψ0_ne : ψ.primitiveCharacter ≠ 1 := fun h0 ↦
      hψ_ne (by rw [← ψ.changeLevel_primitiveCharacter, h0, map_one])
    have heq_sum : ∑ u : (ZMod q)ˣ, ψ⁻¹ (u : ZMod q) * ((Real.log ‖1 - unitExp q u‖ : ℝ) : ℂ) =
        ∑ u : (ZMod q)ˣ, ψ.primitiveCharacter⁻¹ ((u : ZMod q).val : ZMod f) *
          ((Real.log ‖1 - unitExp q u‖ : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      have hψ_u : ψ (u : ZMod q) = ψ.primitiveCharacter ((u : ZMod q).val : ZMod f) := by
        conv_lhs => rw [← ψ.changeLevel_primitiveCharacter]
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hf_dvd, ZMod.cast_eq_val]
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', hψ_u]
    rw [heq_sum]
    refine sum_log_norm_changeLevel_ne_zero hf_gt1 hψ0_prim hψ0_even hψ0_ne q hf_dvd ?_
    intro p hp hpq hpf hψ0_p
    let m : ℕ := q.factorization p
    have hm : 1 ≤ m := (hp.dvd_iff_one_le_factorization (by omega : q ≠ 0)).mp hpq
    let d : ℕ := q / p ^ m
    have hd_mul : d * p ^ m = q := Nat.div_mul_cancel (Nat.ordProj_dvd q p)
    have hcop : d.Coprime p := (Nat.coprime_ordCompl hp (by omega : q ≠ 0)).symm
    have hf_dvd_d : f ∣ d :=
      ((hp.coprime_iff_not_dvd.mpr hpf).symm.pow_right m).dvd_of_dvd_mul_right
        (hd_mul.symm ▸ hf_dvd)
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hd_mul; omega
    have : NeZero d := ⟨hd_pos.ne'⟩
    let ψd : DirichletCharacter ℂ d := DirichletCharacter.changeLevel hf_dvd_d ψ.primitiveCharacter
    have htop := hgen p m d hp hm hcop hd_mul.symm
    have hker_iff (u : (ZMod d)ˣ) : u ∈ ψd.toUnitHom.ker ↔ ψd (u : ZMod d) = 1 := by
      rw [MonoidHom.mem_ker, ← Units.val_inj, Units.val_one]
      rfl
    have hle : Subgroup.closure
        ({(-1 : (ZMod d)ˣ), ZMod.unitOfCoprime p hcop.symm} : Set (ZMod d)ˣ) ≤
        ψd.toUnitHom.ker := by
      rw [Subgroup.closure_le]
      rintro u (rfl | rfl)
      · change (-1 : (ZMod d)ˣ) ∈ ψd.toUnitHom.ker
        rw [hker_iff]
        dsimp only [ψd]
        rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hf_dvd_d, Units.val_neg, Units.val_one,
          ZMod.cast_neg (by omega : f ∣ d), ZMod.cast_one (by omega : f ∣ d)]
        exact hψ0_even
      · change ZMod.unitOfCoprime p hcop.symm ∈ ψd.toUnitHom.ker
        rw [hker_iff]
        dsimp only [ψd]
        have hcop_z : IsCoprime (p : ℤ) (d : ℕ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
        rw [ZMod.coe_unitOfCoprime]
        have h :=
          DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ.primitiveCharacter hf_dvd_d hcop_z
        rw [Int.cast_natCast, Int.cast_natCast] at h
        exact h.trans hψ0_p
    rw [htop, top_le_iff] at hle
    have hψd_eq1 : ψd = 1 := by
      ext u
      have hmem : u ∈ ψd.toUnitHom.ker := hle ▸ Subgroup.mem_top u
      rw [hker_iff] at hmem
      rw [MulChar.one_apply u.isUnit]
      exact hmem
    have hψ0_eq1 : ψ.primitiveCharacter = 1 := by
      ext uf
      obtain ⟨ud, hud⟩ := ZMod.unitsMap_surjective hf_dvd_d uf
      have h1 : ψd (ud : ZMod d) = 1 := by rw [hψd_eq1, MulChar.one_apply ud.isUnit]
      dsimp only [ψd] at h1
      rw [DirichletCharacter.changeLevel_eq_cast_of_dvd _ hf_dvd_d] at h1
      have hcast : ((ud : ZMod d).cast : ZMod f) = (uf : ZMod f) := by
        rw [← hud]; rfl
      rw [hcast] at h1
      rw [MulChar.one_apply uf.isUnit]
      exact h1
    exact hψ0_ne hψ0_eq1
  have hconst := totient_mul_eq_sum_of_even_char_sum_ne_zero hq c hc_even hc_sum hchar
  have hsum_zero : ∑ v : (ZMod q)ˣ, c v = 0 := by
    have h1 := hconst 1; rw [hc_one, mul_zero] at h1; exact h1.symm
  have htot_ne : (q.totient : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
  let a1 : cyclotomicLogIndices1 q := ⟨a.1, cyclotomicLogIndices2_subset_1 q a.2⟩
  have hca : c (logIndex1ToUnit a1) = 0 := by
    have h := hconst (logIndex1ToUnit a1); rw [hsum_zero] at h
    exact (mul_eq_zero.mp h).resolve_left htot_ne
  dsimp only [c] at hca
  rw [unitToLogIndex1_logIndex1ToUnit hq hodd a1] at hca
  change (if h2 : a.1 ∈ cyclotomicLogIndices2 q then c₀ ⟨a.1, h2⟩ else 0) = 0 at hca
  rwa [dite_eq_left_of_eq_true (eq_true a.2)] at hca

private lemma allPrimeComplementsGenerated_of_linearIndependent_rat_cyclotomicLogVal2 {q : ℕ}
    (hq : 3 ≤ q) (hodd : Odd q)
    (hli : LinearIndependent ℚ (fun a : cyclotomicLogIndices2 q ↦ cyclotomicLogVal q a.1)) :
    AllPrimeComplementsGenerated q := by
  classical
  have : NeZero q := ⟨by omega⟩
  intro p a d hp ha hcop hq_eq
  by_contra hne_top
  have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦ by rw [hd0, zero_mul] at hq_eq; omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_gt1 : 1 < d := by
    by_contra hd1
    have hd_eq1 : d = 1 := by omega
    subst hd_eq1
    exact hne_top (Subsingleton.elim _ _)
  let H : Subgroup (ZMod d)ˣ :=
    Subgroup.closure ({(-1 : (ZMod d)ˣ), ZMod.unitOfCoprime p hcop.symm} : Set (ZMod d)ˣ)
  have hH_ne : H ≠ ⊤ := hne_top
  have hex : ∃ u₀ : (ZMod d)ˣ, u₀ ∉ H := by
    by_contra hall; push Not at hall
    exact hH_ne (eq_top_iff.mpr fun u _ ↦ hall u)
  obtain ⟨u₀, hu₀⟩ := hex
  have hneg_mem : (-1 : (ZMod d)ˣ) ∈ H := Subgroup.subset_closure (Set.mem_insert _ _)
  have hp_mem : ZMod.unitOfCoprime p hcop.symm ∈ H :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  let χ : ZMod d → ℚ := fun z ↦
    if hz : IsUnit z then if hz.unit * u₀⁻¹ ∈ H then 1 else 0 else 0
  have hχ_unit (u : (ZMod d)ˣ) : χ (u : ZMod d) = if u * u₀⁻¹ ∈ H then 1 else 0 := by
    dsimp only [χ]
    rw [dite_eq_left_of_eq_true (eq_true u.isUnit)]
    have : u.isUnit.unit = u := Units.ext (IsUnit.unit_spec u.isUnit)
    rw [this]
  have hχ_one : χ 1 = 0 := by
    have h := hχ_unit 1
    rw [Units.val_one] at h
    rw [h, one_mul, Subgroup.inv_mem_iff, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hu₀)]
  have hχ_neg (z : ZMod d) : χ (-z) = χ z := by
    by_cases hz : IsUnit z
    · rcases hz with ⟨u, rfl⟩
      rw [← Units.val_neg, hχ_unit (-u), hχ_unit u]
      have hiff : (-u) * u₀⁻¹ ∈ H ↔ u * u₀⁻¹ ∈ H := by
        have heq : (-u) * u₀⁻¹ = (-1) * (u * u₀⁻¹) := Units.ext (by simp)
        rw [heq]; exact H.mul_mem_cancel_left hneg_mem
      simp only [hiff]
    · have hnz : ¬ IsUnit (-z) := fun h ↦ hz (by simpa using h.neg)
      dsimp only [χ]
      rw [dite_eq_right_of_eq_false (eq_false hnz), dite_eq_right_of_eq_false (eq_false hz)]
  have hχ_mul_p (z : ZMod d) : χ ((p : ZMod d) * z) = χ z := by
    let up : (ZMod d)ˣ := ZMod.unitOfCoprime p hcop.symm
    have hup_coe : (up : ZMod d) = p := ZMod.coe_unitOfCoprime p hcop.symm
    by_cases hz : IsUnit z
    · rcases hz with ⟨u, rfl⟩
      rw [← hup_coe, ← Units.val_mul, hχ_unit (up * u), hχ_unit u]
      have hiff : (up * u) * u₀⁻¹ ∈ H ↔ u * u₀⁻¹ ∈ H := by
        rw [mul_assoc]; exact H.mul_mem_cancel_left hp_mem
      simp only [hiff]
    · have hnz : ¬ IsUnit ((p : ZMod d) * z) := by
        rw [← hup_coe, IsUnit.mul_iff]; exact fun h ↦ hz h.2
      dsimp only [χ]
      rw [dite_eq_right_of_eq_false (eq_false hnz), dite_eq_right_of_eq_false (eq_false hz)]
  have hsum_zero_c : ∑ u : (ZMod q)ˣ,
      ((χ ((u : ZMod q).val : ZMod d) : ℚ) : ℂ) * ((Real.log ‖1 - unitExp q u‖ : ℝ) : ℂ) = 0 := by
    have hgen : ∀ (M : ℕ) [NeZero M], M = d * p ^ a →
        ∑ u : (ZMod M)ˣ,
          ((χ ((u : ZMod M).val : ZMod d) : ℚ) : ℂ) *
            ((Real.log ‖1 - unitExp M u‖ : ℝ) : ℂ) = 0 := by
      rintro _ _ rfl
      have hpa_pos : 1 ≤ p ^ a := Nat.one_le_pow a p hp.pos
      have hpa1_pos : 1 ≤ p ^ (a - 1) := Nat.one_le_pow (a - 1) p hp.pos
      let term (x : ℕ) : ℂ := ((χ (x : ZMod d) : ℚ) : ℂ) *
        ((Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I *
          (x : ℂ) / ((d * p ^ a : ℕ) : ℂ))‖ : ℝ) : ℂ)
      have hlhs : ∑ u : (ZMod (d * p ^ a))ˣ,
          ((χ ((u : ZMod (d * p ^ a)).val : ZMod d) : ℚ) : ℂ) *
            ((Real.log ‖1 - unitExp (d * p ^ a) u‖ : ℝ) : ℂ) =
          ∑ x ∈ (Finset.range (d * p ^ a)).filter (fun x ↦ x.Coprime (d * p ^ a)), term x := by
        rw [← sum_units_eq_range_filter_coprime term]
        refine Finset.sum_congr rfl fun u _ ↦ by dsimp only [term]; rw [unitExp_eq_div]
      rw [hlhs]
      let S := (Finset.range (d * p ^ a)).filter (fun x ↦ x.Coprime d)
      have hpart := (Finset.sum_filter_add_sum_filter_not S (fun x ↦ ¬ p ∣ x) term).symm
      have hS_not_dvd : S.filter (fun x ↦ ¬ p ∣ x) =
          (Finset.range (d * p ^ a)).filter (fun x ↦ x.Coprime (d * p ^ a)) := by
        ext x; simp only [S, Finset.mem_filter, Finset.mem_range]
        rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega : 0 < a),
          hp.coprime_iff_not_dvd.symm, Nat.coprime_comm (m := p) (n := x), and_assoc]
      have hS_dvd : S.filter (fun x ↦ ¬ ¬ p ∣ x) =
          (Finset.range (d * p ^ a)).filter (fun x ↦ x.Coprime d ∧ p ∣ x) := by
        ext x; simp only [S, Finset.mem_filter, not_not, and_assoc]
      rw [hS_not_dvd, hS_dvd] at hpart
      have hsum_S : ∑ x ∈ S, term x =
          ∑ b : (ZMod d)ˣ, ((χ (b : ZMod d) : ℚ) : ℂ) *
            ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) :=
        sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hd_gt1 hpa_pos
          (fun z ↦ ((χ z : ℚ) : ℂ))
      have hsum_dvd :
          ∑ x ∈ (Finset.range (d * p ^ a)).filter (fun x ↦ x.Coprime d ∧ p ∣ x), term x =
            ∑ b : (ZMod d)ˣ, ((χ (b : ZMod d) : ℚ) : ℂ) *
              ((Real.log ‖1 - unitExp d b‖ : ℝ) : ℂ) := by
        rw [← sum_weighted_log_norm_one_sub_exp_mul_filter_coprime hd_gt1 hpa1_pos
          (fun z ↦ ((χ z : ℚ) : ℂ))]
        have hpa_eq : d * p ^ a = p * (d * p ^ (a - 1)) := by
          have : p ^ a = p * p ^ (a - 1) := by rw [← pow_succ', Nat.sub_add_cancel ha]
          rw [this]; ring
        refine (Finset.sum_nbij (fun y : ℕ ↦ p * y) ?_ ?_ ?_ ?_).symm
        · intro y hy; rcases Finset.mem_filter.mp hy with ⟨hyr, hyc⟩
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨hpa_eq ▸ Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hyr) hp.pos,
            Nat.Coprime.mul_left hcop.symm hyc, dvd_mul_right p y⟩
        · intro y₁ _ y₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
        · intro x hx; rcases Finset.mem_filter.mp hx with ⟨hxr, hxc, ⟨y, rfl⟩⟩
          exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
            (Nat.lt_of_mul_lt_mul_left (hpa_eq ▸ Finset.mem_range.mp hxr)),
            (Nat.coprime_mul_iff_left.mp hxc).2⟩, rfl⟩
        · intro y _; dsimp only [term]
          have hχ_eq : χ ((p * y : ℕ) : ZMod d) = χ (y : ZMod d) := by
            push_cast; exact hχ_mul_p (y : ZMod d)
          have hdiv_eq :
              2 * Real.pi * Complex.I * ((p * y : ℕ) : ℂ) / ((d * p ^ a : ℕ) : ℂ) =
                2 * Real.pi * Complex.I * (y : ℂ) / ((d * p ^ (a - 1) : ℕ) : ℂ) := by
            have hp_c_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hpa_c : ((d * p ^ a : ℕ) : ℂ) = (p : ℂ) * ((d * p ^ (a - 1) : ℕ) : ℂ) := by
              exact_mod_cast hpa_eq
            rw [hpa_c]; push_cast; field_simp [hp_c_ne]
          rw [hχ_eq, hdiv_eq]
      rw [hsum_S, hsum_dvd] at hpart
      linear_combination -hpart
    exact hgen q hq_eq
  have hsum_zero_r : ∑ u : (ZMod q)ˣ,
      (χ ((u : ZMod q).val : ZMod d) : ℝ) * Real.log ‖1 - unitExp q u‖ = 0 := by
    exact_mod_cast hsum_zero_c
  have hd_dvd_q : d ∣ q := ⟨p ^ a, hq_eq⟩
  have hχ_fold (u : (ZMod q)ˣ) :
      χ ((unitToLogIndex1 hq hodd u).1 : ZMod d) = χ ((u : ZMod q).val : ZMod d) := by
    rw [unitToLogIndex1_def]; dsimp only
    have hu_lt : (u : ZMod q).val < q := ZMod.val_lt (u : ZMod q)
    rw [foldedResidue_of_lt hu_lt]
    rcases min_cases (u : ZMod q).val (q - (u : ZMod q).val) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [hmin]
    · rw [hmin, Nat.cast_sub hu_lt.le, (ZMod.natCast_eq_zero_iff q d).mpr hd_dvd_q, zero_sub,
        hχ_neg]
  have hsum_idx1 : ∑ b : cyclotomicLogIndices1 q,
      (χ (b.1 : ZMod d) : ℝ) * cyclotomicLogVal q b.1 = 0 := by
    have h2 := sum_units_eq_two_mul_sum_cyclotomicLogIndices1 hq hodd
      (fun b ↦ (χ (b.1 : ZMod d) : ℝ) * cyclotomicLogVal q b.1)
    have hrew : ∑ u : (ZMod q)ˣ,
        (χ ((unitToLogIndex1 hq hodd u).1 : ZMod d) : ℝ) *
          cyclotomicLogVal q (unitToLogIndex1 hq hodd u).1 = 0 := by
      simp_rw [hχ_fold, ← log_norm_one_sub_unitExp_eq_cyclotomicLogVal hq hodd]
      exact hsum_zero_r
    rw [hrew] at h2; linarith
  have hsum_idx2 : ∑ b : cyclotomicLogIndices2 q,
      (χ (b.1 : ZMod d)) • cyclotomicLogVal q b.1 = 0 := by
    have hsub : ∑ b : cyclotomicLogIndices2 q,
        (χ (b.1 : ZMod d) : ℝ) * cyclotomicLogVal q b.1 =
        ∑ b : cyclotomicLogIndices1 q, (χ (b.1 : ZMod d) : ℝ) * cyclotomicLogVal q b.1 := by
      let f (x : ℕ) : ℝ := (χ (x : ZMod d) : ℝ) * cyclotomicLogVal q x
      have h2 : ∑ b : cyclotomicLogIndices2 q, f b.1 = ∑ x ∈ cyclotomicLogIndices2 q, f x := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_attach (cyclotomicLogIndices2 q) f
      have h1 : ∑ b : cyclotomicLogIndices1 q, f b.1 = ∑ x ∈ cyclotomicLogIndices1 q, f x := by
        rw [Finset.univ_eq_attach]; exact Finset.sum_attach (cyclotomicLogIndices1 q) f
      change ∑ b : cyclotomicLogIndices2 q, f b.1 = ∑ b : cyclotomicLogIndices1 q, f b.1
      rw [h2, h1]
      refine Finset.sum_subset (cyclotomicLogIndices2_subset_1 q) fun x hx1 hx2 ↦ ?_
      rw [mem_cyclotomicLogIndices1_iff] at hx1
      rw [mem_cyclotomicLogIndices2_iff] at hx2
      have hx_eq1 : x = 1 := by omega
      dsimp only [f]; rw [hx_eq1, Nat.cast_one, hχ_one, Rat.cast_zero, zero_mul]
    simpa [Rat.smul_def] using hsub.trans hsum_idx1
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hd_dvd_q u₀
  have hv_val : ((v : ZMod q).val : ZMod d) = (u₀ : ZMod d) := by
    have h1 : ZMod.castHom hd_dvd_q (ZMod d) (v : ZMod q) = (u₀ : ZMod d) := by
      rw [← hv]; rfl
    rw [← ZMod.natCast_zmod_val (v : ZMod q), map_natCast] at h1
    exact h1
  let b₀ := unitToLogIndex1 hq hodd v
  have hb₀_ne1 : b₀.1 ≠ 1 := by
    intro hb1
    have hfold : foldedResidue q (v : ZMod q).val = 1 := by
      dsimp only [b₀] at hb1; rw [unitToLogIndex1_def] at hb1; exact hb1
    rcases (foldedResidue_eq_one_iff hq (ZMod.val_lt (v : ZMod q))).mp hfold with hv1 | hvm1
    · rw [hv1, Nat.cast_one] at hv_val
      have hu₀_eq1 : u₀ = 1 := Units.ext hv_val.symm
      exact hu₀ (hu₀_eq1 ▸ H.one_mem)
    · rw [hvm1, Nat.cast_sub (by omega : 1 ≤ q), (ZMod.natCast_eq_zero_iff q d).mpr hd_dvd_q,
        Nat.cast_one, zero_sub] at hv_val
      have hu₀_eqm1 : u₀ = -1 := Units.ext hv_val.symm
      exact hu₀ (hu₀_eqm1 ▸ hneg_mem)
  have hb₀_mem2 : b₀.1 ∈ cyclotomicLogIndices2 q := by
    have h1 := mem_cyclotomicLogIndices1_iff.mp b₀.2
    rw [mem_cyclotomicLogIndices2_iff]; exact ⟨⟨by omega, h1.1.2⟩, h1.2⟩
  have hzero := Fintype.linearIndependent_iff.mp hli (fun b ↦ χ (b.1 : ZMod d)) hsum_idx2
    ⟨b₀.1, hb₀_mem2⟩
  have hval1 : χ (b₀.1 : ZMod d) = 1 := by
    rw [hχ_fold v, hv_val, hχ_unit u₀, mul_inv_cancel,
      ite_eq_left_iff.mpr (fun h ↦ absurd H.one_mem h)]
  exact one_ne_zero (hval1.symm.trans hzero)

/-- Analytic characterization of $\mathbb{Q}$-linear independence of $L_2(q)$: for every odd
$q \ge 3$, $L_2(q)$ is $\mathbb{Q}$-linearly independent if and only if for every maximal
prime-power factor $p^a \parallel q$ with complement $d = q / p^a$, the subgroup
$\langle -1, p \rangle$ generates all of $(\mathbb{Z}/d\mathbb{Z})^{\times}$. -/
theorem linearIndependent_rat_cyclotomicLogVal2_iff_allPrimeComplementsGenerated {q : ℕ}
    (hq : 3 ≤ q) (hodd : Odd q) :
    LinearIndependent ℚ (fun a : cyclotomicLogIndices2 q ↦ cyclotomicLogVal q a.1) ↔
      AllPrimeComplementsGenerated q :=
  ⟨allPrimeComplementsGenerated_of_linearIndependent_rat_cyclotomicLogVal2 hq hodd,
    linearIndependent_rat_cyclotomicLogVal2_of_allPrimeComplementsGenerated hq hodd⟩

end AnalyticCharacterization

end Papers.arxiv_2304_14141
