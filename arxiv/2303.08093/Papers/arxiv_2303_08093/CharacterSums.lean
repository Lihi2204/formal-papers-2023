module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nguyen, "A note on $\theta_2$",
   arXiv:2303.08093v1, https://arxiv.org/abs/2303.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Kloosterman.HyperKloosterman
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta
import PaperLib.NumberTheory.LSeries.HurwitzDirichlet
import PaperLib.NumberTheory.Sieve.VaughanCharacterSum
import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import TauCeti.NumberTheory.DirichletCharacter.Even

/-!
# Functional Equations, Character Sums, and Mellin Inversion

This module proves the asymmetric functional equations for the Riemann zeta function and
primitive Dirichlet $L$-functions, parity-separated orthogonality relations for primitive
Dirichlet characters modulo an odd prime $p$, parity-separated character sums weighted by powers
of Gauss sums in terms of hyper-Kloosterman sums and additive characters, and Mellin inversion
for compactly supported smooth weights with rapid vertical decay.

It also provides explicit counterexamples at modulus $3$ documenting verified sign and constant
discrepancies in the preprint's parity-separated orthogonality and Gauss-sum identities, alongside
their exact repaired formulas. All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_08093

open Complex DirichletCharacter MeasureTheory

/-! ## Asymmetric functional equations for $\zeta(s)$ and $L(s, \chi)$ -/

/-- Asymmetric functional equation for the Riemann zeta function: for every $s \in \mathbb{C}$
avoiding $1$ and the non-positive integers,
$\zeta(1 - s) = 2^{1 - s} \pi^{-s} \sin\!\left(\frac{(1 - s)\pi}{2}\right) \Gamma(s)\,\zeta(s)$.
-/
theorem fe_riemannZeta {s : ℂ} (hs : ∀ n : ℕ, s ≠ -n) (hs1 : s ≠ 1) :
    riemannZeta (1 - s) =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) *
        Complex.sin ((1 - s) * Real.pi / 2) * Complex.Gamma s * riemannZeta s := by
  rw [riemannZeta_one_sub hs hs1]
  have hpow : (2 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) =
      (2 : ℂ) ^ (1 - s) * (Real.pi : ℂ) ^ (-s) := by
    have hsplit : (2 * (Real.pi : ℂ)) ^ (-s) = (2 : ℂ) ^ (-s) * (Real.pi : ℂ) ^ (-s) := by
      simpa using Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2)
        Real.pi_pos.le (-s)
    rw [hsplit, ← mul_assoc]
    congr 1
    conv_lhs => enter [1]; rw [← Complex.cpow_one (2 : ℂ)]
    rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0), sub_eq_add_neg]
  have hsin : Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.sin ((1 - s) * (Real.pi : ℂ) / 2) := by
    rw [← Complex.sin_pi_div_two_sub]
    congr 1
    ring
  rw [hsin]
  linear_combination (Complex.Gamma s * Complex.sin ((1 - s) * Real.pi / 2) *
    riemannZeta s) * hpow

/-- Parity indicator of a Dirichlet character: $0$ if $\chi$ is even and $1$ if $\chi$ is odd. -/
noncomputable def charParity {d : ℕ} (χ : DirichletCharacter ℂ d) : ℕ := by
  classical exact if χ.Even then 0 else 1

/-- Explicit conditional formula for `charParity`. -/
theorem charParity_def {d : ℕ} (χ : DirichletCharacter ℂ d) [Decidable χ.Even] :
    charParity χ = if χ.Even then 0 else 1 := by
  unfold charParity
  congr

/-- The parity indicator of an even Dirichlet character is $0$. -/
@[simp]
theorem charParity_even {d : ℕ} {χ : DirichletCharacter ℂ d} (hχ : χ.Even) :
    charParity χ = 0 := by
  classical
  simp [charParity, hχ]

/-- The parity indicator of an odd Dirichlet character is $1$. -/
@[simp]
theorem charParity_odd {d : ℕ} {χ : DirichletCharacter ℂ d} (hχ : χ.Odd) :
    charParity χ = 1 := by
  classical
  simp [charParity, hχ.not_even]

private lemma odd_inv_iff {d : ℕ} (χ : DirichletCharacter ℂ d) :
    χ⁻¹.Odd ↔ χ.Odd := by
  constructor
  · intro ho
    rcases χ.even_or_odd with he | h
    · exact (χ⁻¹.not_even_and_odd ⟨(even_inv_iff χ).mpr he, ho⟩).elim
    · exact h
  · intro ho
    rcases χ⁻¹.even_or_odd with he | h
    · exact (χ.not_even_and_odd ⟨(even_inv_iff χ).mp he, ho⟩).elim
    · exact h

/-- Inverting a Dirichlet character preserves its parity indicator. -/
@[simp]
theorem charParity_inv {d : ℕ} (χ : DirichletCharacter ℂ d) :
    charParity χ⁻¹ = charParity χ := by
  rcases χ.even_or_odd with h | h
  · rw [charParity_even h, charParity_even ((even_inv_iff χ).mpr h)]
  · rw [charParity_odd h, charParity_odd ((odd_inv_iff χ).mpr h)]

/-- The archimedean gamma factor of $\chi$ is $\Gamma_{\mathbb{R}}(s + \mathfrak{a}(\chi))$. -/
theorem gammaFactor_eq_Gammaℝ_add_charParity {d : ℕ} (χ : DirichletCharacter ℂ d)
    (s : ℂ) : χ.gammaFactor s = Complex.Gammaℝ (s + (charParity χ : ℂ)) := by
  rcases χ.even_or_odd with h | h
  · rw [h.gammaFactor_def, charParity_even h]
    simp
  · rw [h.gammaFactor_def, charParity_odd h]
    simp

private lemma neg_one_div_I_pow_charParity {d : ℕ} (χ : DirichletCharacter ℂ d) :
    χ (-1) / Complex.I ^ (charParity χ) = Complex.I ^ (charParity χ) := by
  rcases χ.even_or_odd with h | h
  · rw [charParity_even h, pow_zero, div_one]
    exact h
  · rw [charParity_odd h, pow_one, h]
    rw [div_eq_iff Complex.I_ne_zero, Complex.I_mul_I]

private lemma gammaFactor_ne_zero_of_Gamma_ne_zero {d : ℕ}
    (χ : DirichletCharacter ℂ d) {s : ℂ}
    (hΓ : Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0) :
    χ.gammaFactor s ≠ 0 := by
  rw [gammaFactor_eq_Gammaℝ_add_charParity, Complex.Gammaℝ_def]
  have hpi : (Real.pi : ℂ) ^ (-(s + (charParity χ : ℂ)) / 2) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  exact mul_ne_zero hpi hΓ

/-- Asymmetric functional equation for a primitive Dirichlet $L$-function of modulus $d \ne 1$,
expressing $L(1 - s, \overline{\chi})$ in terms of $L(s, \chi)$, the conjugate Gauss sum
$\overline{\tau(\chi)}$, and the ratio of Gamma functions. -/
theorem fe_LFunction {d : ℕ} [NeZero d] (hd : d ≠ 1) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) {s : ℂ}
    (hΓ : Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) ≠ 0)
    (hΓ' : Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0) :
    χ⁻¹.LFunction (1 - s) =
      Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) * (d : ℂ) ^ (s - 1) *
        (Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
          Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)) *
        starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) * χ.LFunction s := by
  classical
  have hfe := hχ.LFunction_inv_eq_of_functionalEq hd (s := 1 - s)
    (gammaFactor_ne_zero_of_Gamma_ne_zero χ hΓ)
    (by simpa [sub_sub_cancel] using gammaFactor_ne_zero_of_Gamma_ne_zero χ hΓ')
  rw [sub_sub_cancel] at hfe
  rw [hfe]
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hd_pow : (d : ℂ) ^ (1 / 2 - (1 - s)) / (d : ℂ) ^ (1 / 2 : ℂ) = (d : ℂ) ^ (s - 1) := by
    rw [← Complex.cpow_sub _ _ hd0]
    congr 1
    ring
  have hgamma_ratio :
      χ.gammaFactor s / χ.gammaFactor (1 - s) =
        (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) *
          (Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
            Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2)) := by
    rw [gammaFactor_eq_Gammaℝ_add_charParity, gammaFactor_eq_Gammaℝ_add_charParity,
      Complex.Gammaℝ_def, Complex.Gammaℝ_def, mul_div_mul_comm, ← Complex.cpow_sub _ _ hpi0]
    congr 2
    ring
  have hite : (if χ.Even then (0 : ℕ) else 1) = charParity χ := by
    rcases χ.even_or_odd with h | h
    · rw [charParity_even h, ite_eq_left_iff.mpr (fun hne ↦ (hne h).elim)]
    · have hne : ¬χ.Even := h.not_even
      rw [charParity_odd h, ite_eq_right_iff.mpr (fun he ↦ (hne he).elim)]
  have hgauss :
      gaussSum χ⁻¹ ZMod.stdAddChar / Complex.I ^ (if χ.Even then 0 else 1) =
        Complex.I ^ (charParity χ) * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) := by
    rw [hite, gaussSum_inv_eq_conj, mul_div_right_comm, neg_one_div_I_pow_charParity]
  rw [hgamma_ratio, hgauss]
  calc
    (d : ℂ) ^ (1 / 2 - (1 - s)) *
        (Complex.I ^ charParity χ * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) /
          (d : ℂ) ^ (1 / 2 : ℂ)) *
        ((Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) *
          (Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
            Complex.Gamma ((1 - s + (charParity χ : ℂ)) / 2))) *
        χ.LFunction s
      = Complex.I ^ charParity χ * (Real.pi : ℂ) ^ ((1 / 2 : ℂ) - s) *
          ((d : ℂ) ^ (1 / 2 - (1 - s)) / (d : ℂ) ^ (1 / 2 : ℂ)) *
          (Complex.Gamma ((s + (charParity χ : ℂ)) / 2) /
            Complex.Gamma ((1 - s + (charParity χ : ℂ)) / 2)) *
          starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) * χ.LFunction s := by ring
    _ = _ := by rw [hd_pow]

/-- Functional equation for a primitive Dirichlet $L$-function evaluated at $s$, obtained from
`fe_LFunction` by replacing $s$ with $1 - s$. -/
theorem fe_LFunction_apply {d : ℕ} [NeZero d] (hd : d ≠ 1) {χ : DirichletCharacter ℂ d}
    (hχ : χ.IsPrimitive) {s : ℂ}
    (hΓ : Complex.Gamma ((s + (charParity χ : ℂ)) / 2) ≠ 0)
    (hΓ' : Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) ≠ 0) :
    χ⁻¹.LFunction s =
      Complex.I ^ (charParity χ) * (Real.pi : ℂ) ^ (s - 1 / 2) * (d : ℂ) ^ (-s) *
        (Complex.Gamma (((1 - s) + (charParity χ : ℂ)) / 2) /
          Complex.Gamma ((s + (charParity χ : ℂ)) / 2)) *
        starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) * χ.LFunction (1 - s) := by
  have h := fe_LFunction hd hχ (s := 1 - s) (by simpa [sub_sub_cancel] using hΓ) hΓ'
  have hexp1 : (1 / 2 : ℂ) - (1 - s) = s - 1 / 2 := by ring
  have hexp2 : (1 - s) - 1 = -s := by ring
  rw [sub_sub_cancel, hexp1, hexp2] at h
  exact h

/-! ## Orthogonality of primitive, even primitive, and odd primitive characters modulo $p$ -/

/-- The finite set of non-principal Dirichlet characters modulo $p$. For prime $p$, these are
precisely the primitive Dirichlet characters modulo $p$. -/
noncomputable def primChars (p : ℕ) : Finset (DirichletCharacter ℂ p) := by
  classical exact Finset.univ.filter (· ≠ 1)

/-- The finite set of even non-principal Dirichlet characters modulo $p$. -/
noncomputable def evenPrimChars (p : ℕ) : Finset (DirichletCharacter ℂ p) := by
  classical exact Finset.univ.filter (fun χ ↦ χ ≠ 1 ∧ χ.Even)

/-- The finite set of odd non-principal Dirichlet characters modulo $p$. -/
noncomputable def oddPrimChars (p : ℕ) : Finset (DirichletCharacter ℂ p) := by
  classical exact Finset.univ.filter (fun χ ↦ χ ≠ 1 ∧ χ.Odd)

/-- Explicit filter definition of `primChars`. -/
theorem primChars_def (p : ℕ) [DecidableEq (DirichletCharacter ℂ p)] :
    primChars p = Finset.univ.filter (· ≠ 1) := by
  unfold primChars
  congr

/-- Explicit filter definition of `evenPrimChars`. -/
theorem evenPrimChars_def (p : ℕ)
    [DecidablePred fun χ : DirichletCharacter ℂ p ↦ χ ≠ 1 ∧ χ.Even] :
    evenPrimChars p = Finset.univ.filter (fun χ ↦ χ ≠ 1 ∧ χ.Even) := by
  unfold evenPrimChars
  congr

/-- Explicit filter definition of `oddPrimChars`. -/
theorem oddPrimChars_def (p : ℕ)
    [DecidablePred fun χ : DirichletCharacter ℂ p ↦ χ ≠ 1 ∧ χ.Odd] :
    oddPrimChars p = Finset.univ.filter (fun χ ↦ χ ≠ 1 ∧ χ.Odd) := by
  unfold oddPrimChars
  congr

/-- Membership in `primChars p` is non-principality. -/
@[simp]
theorem mem_primChars {p : ℕ} {χ : DirichletCharacter ℂ p} :
    χ ∈ primChars p ↔ χ ≠ 1 := by
  classical simp [primChars]

/-- Membership in `evenPrimChars p` is being non-principal and even. -/
@[simp]
theorem mem_evenPrimChars {p : ℕ} {χ : DirichletCharacter ℂ p} :
    χ ∈ evenPrimChars p ↔ χ ≠ 1 ∧ χ.Even := by
  classical simp [evenPrimChars]

/-- Membership in `oddPrimChars p` is being non-principal and odd. -/
@[simp]
theorem mem_oddPrimChars {p : ℕ} {χ : DirichletCharacter ℂ p} :
    χ ∈ oddPrimChars p ↔ χ ≠ 1 ∧ χ.Odd := by
  classical simp [oddPrimChars]

/-- For prime modulus $p$, membership in `primChars p` is equivalent to primitivity. -/
theorem mem_primChars_iff_isPrimitive {p : ℕ} [Fact p.Prime] {χ : DirichletCharacter ℂ p} :
    χ ∈ primChars p ↔ χ.IsPrimitive := by
  rw [mem_primChars, DirichletCharacter.isPrimitive_iff_ne_one_of_prime (Fact.out : p.Prime)]

/-- Even and odd primitive characters modulo $p$ are disjoint. -/
theorem disjoint_evenPrimChars_oddPrimChars (p : ℕ) :
    Disjoint (evenPrimChars p) (oddPrimChars p) := by
  rw [Finset.disjoint_left]
  intro χ hE hO
  exact χ.not_even_and_odd ⟨(mem_evenPrimChars.mp hE).2, (mem_oddPrimChars.mp hO).2⟩

/-- Every primitive character modulo $p$ is either even or odd. -/
theorem evenPrimChars_union_oddPrimChars (p : ℕ)
    [DecidableEq (DirichletCharacter ℂ p)] :
    evenPrimChars p ∪ oddPrimChars p = primChars p := by
  ext χ
  simp only [Finset.mem_union, mem_evenPrimChars, mem_oddPrimChars, mem_primChars]
  constructor
  · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
  · intro h
    rcases χ.even_or_odd with he | ho
    · exact .inl ⟨h, he⟩
    · exact .inr ⟨h, ho⟩

private lemma conj_char_apply {p : ℕ} (χ : DirichletCharacter ℂ p) (x : ZMod p) :
    starRingEnd ℂ (χ x) = χ⁻¹ x := by
  change star (χ x) = χ⁻¹ x
  rw [← MulChar.star_apply, MulChar.star_eq_inv]

private lemma unit_neg_ne_self {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (B : (ZMod p)ˣ) :
    B ≠ -B := by
  intro h
  have hval : (B : ZMod p) = -(B : ZMod p) := congrArg Units.val h
  have h2B : (2 : ZMod p) * (B : ZMod p) = 0 := by
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp hval
  have h2 : (2 : ZMod p) = 0 :=
    (mul_eq_zero.mp h2B).resolve_right (Units.ne_zero B)
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  have hp2 : p = 2 :=
    (Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left (Fact.out : p.Prime).ne_one
  exact hp hp2

private lemma sum_allChars_mul_conj {p : ℕ} [Fact p.Prime] (A B : (ZMod p)ˣ) :
    ∑ χ : DirichletCharacter ℂ p, χ A * starRingEnd ℂ (χ B) =
      if A = B then (p : ℂ) - 1 else 0 := by
  have hterm (χ : DirichletCharacter ℂ p) :
      χ A * starRingEnd ℂ (χ B) = χ ((A * B⁻¹ : (ZMod p)ˣ) : ZMod p) := by
    rw [conj_char_apply, MulChar.inv_apply', Units.val_mul, map_mul, Units.val_inv_eq_inv_val]
  simp_rw [hterm]
  rw [DirichletCharacter.sum_characters_eq]
  have htot : (p.totient : ℂ) = (p : ℂ) - 1 := by
    rw [Nat.totient_prime (Fact.out : p.Prime), Nat.cast_sub (Fact.out : p.Prime).one_le,
      Nat.cast_one]
  rw [htot]
  by_cases hAB : A = B
  · subst hAB
    have h1 : ((A * A⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by simp
    rw [ite_eq_left_iff.mpr (fun hne ↦ (hne h1).elim),
      ite_eq_left_iff.mpr (fun hne ↦ (hne rfl).elim)]
  · have h1 : ((A * B⁻¹ : (ZMod p)ˣ) : ZMod p) ≠ 1 := by
      intro hval
      apply hAB
      have hu : A * B⁻¹ = 1 := Units.ext hval
      exact mul_inv_eq_one.mp hu
    rw [ite_eq_right_iff.mpr (fun hval ↦ (h1 hval).elim),
      ite_eq_right_iff.mpr (fun hval ↦ (hAB hval).elim)]

/-- Orthogonality of primitive (non-principal) Dirichlet characters modulo a prime $p$. -/
theorem sum_primChars_mul_conj {p : ℕ} [Fact p.Prime] (A B : (ZMod p)ˣ) :
    ∑ χ ∈ primChars p, χ A * starRingEnd ℂ (χ B) =
      if A = B then (p : ℂ) - 2 else -1 := by
  classical
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun χ : DirichletCharacter ℂ p ↦ χ A * starRingEnd ℂ (χ B)) (Finset.mem_univ 1)
  have herase : Finset.univ.erase (1 : DirichletCharacter ℂ p) = primChars p := by
    ext χ; simp
  rw [herase, MulChar.one_apply_coe, MulChar.one_apply_coe, map_one, mul_one,
    sum_allChars_mul_conj] at hsplit
  have hsub : ∑ χ ∈ primChars p, χ A * starRingEnd ℂ (χ B) =
      (if A = B then (p : ℂ) - 1 else 0) - 1 :=
    eq_sub_of_add_eq' hsplit
  rw [hsub]
  split_ifs <;> ring

private lemma sum_evenPrimChars_eq_half {p : ℕ}
    (f : DirichletCharacter ℂ p → ℂ) :
    ∑ χ ∈ evenPrimChars p, f χ =
      (1 / 2 : ℂ) * ∑ χ ∈ primChars p, (1 + χ (-1)) * f χ := by
  classical
  rw [← evenPrimChars_union_oddPrimChars p,
    Finset.sum_union (disjoint_evenPrimChars_oddPrimChars p)]
  have hE : ∑ χ ∈ evenPrimChars p, (1 + χ (-1)) * f χ = 2 * ∑ χ ∈ evenPrimChars p, f χ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hev : χ (-1) = 1 := (mem_evenPrimChars.mp hχ).2
    rw [hev]; ring
  have hO : ∑ χ ∈ oddPrimChars p, (1 + χ (-1)) * f χ = 0 := by
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    have hodd : χ (-1) = -1 := (mem_oddPrimChars.mp hχ).2
    rw [hodd]; ring
  rw [hE, hO, add_zero]
  ring

private lemma sum_oddPrimChars_eq_half {p : ℕ}
    (f : DirichletCharacter ℂ p → ℂ) :
    ∑ χ ∈ oddPrimChars p, f χ =
      (1 / 2 : ℂ) * ∑ χ ∈ primChars p, (1 - χ (-1)) * f χ := by
  classical
  rw [← evenPrimChars_union_oddPrimChars p,
    Finset.sum_union (disjoint_evenPrimChars_oddPrimChars p)]
  have hE : ∑ χ ∈ evenPrimChars p, (1 - χ (-1)) * f χ = 0 := by
    refine Finset.sum_eq_zero fun χ hχ ↦ ?_
    have hev : χ (-1) = 1 := (mem_evenPrimChars.mp hχ).2
    rw [hev]; ring
  have hO : ∑ χ ∈ oddPrimChars p, (1 - χ (-1)) * f χ = 2 * ∑ χ ∈ oddPrimChars p, f χ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ hχ ↦ ?_
    have hodd : χ (-1) = -1 := (mem_oddPrimChars.mp hχ).2
    rw [hodd]; ring
  rw [hE, hO, zero_add]
  ring

/-- Orthogonality of even primitive Dirichlet characters modulo an odd prime $p$. -/
theorem sum_evenPrimChars_mul_conj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : (ZMod p)ˣ) :
    ∑ χ ∈ evenPrimChars p, χ A * starRingEnd ℂ (χ B) =
      (1 / 2 : ℂ) * (if A = B ∨ A = -B then (p : ℂ) - 3 else -2) := by
  rw [sum_evenPrimChars_eq_half]
  have hsplit : ∑ χ ∈ primChars p, (1 + χ (-1)) * (χ A * starRingEnd ℂ (χ B)) =
      (∑ χ ∈ primChars p, χ A * starRingEnd ℂ (χ B)) +
        ∑ χ ∈ primChars p, χ (-A : (ZMod p)ˣ) * starRingEnd ℂ (χ B) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hneg : χ (-A : (ZMod p)ˣ) = χ (-1) * χ A := by
      rw [Units.val_neg, show -(A : ZMod p) = (-1 : ZMod p) * (A : ZMod p) by ring, map_mul]
    rw [hneg]; ring
  rw [hsplit, sum_primChars_mul_conj, sum_primChars_mul_conj]
  have hne : B ≠ -B := unit_neg_ne_self hp B
  by_cases h1 : A = B
  · subst h1
    have h2' : -A ≠ A := fun h ↦ hne (neg_eq_iff_eq_neg.mp h)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2' h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h (.inl rfl)).elim)]
    ring
  · by_cases h2 : A = -B
    · have h2' : -A = B := neg_eq_iff_eq_neg.mpr h2
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h2').elim),
        ite_eq_left_iff.mpr (fun h ↦ (h (.inr h2)).elim)]
      ring
    · have h2' : -A ≠ B := fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)
      have hor : ¬(A = B ∨ A = -B) := not_or.mpr ⟨h1, h2⟩
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hor h).elim)]
      ring

/-- Orthogonality of odd primitive Dirichlet characters modulo an odd prime $p$. -/
theorem sum_oddPrimChars_mul_conj {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (A B : (ZMod p)ˣ) :
    ∑ χ ∈ oddPrimChars p, χ A * starRingEnd ℂ (χ B) =
      (1 / 2 : ℂ) * (if A = B then (p : ℂ) - 1 else if A = -B then 1 - (p : ℂ) else 0) := by
  rw [sum_oddPrimChars_eq_half]
  have hsplit : ∑ χ ∈ primChars p, (1 - χ (-1)) * (χ A * starRingEnd ℂ (χ B)) =
      (∑ χ ∈ primChars p, χ A * starRingEnd ℂ (χ B)) -
        ∑ χ ∈ primChars p, χ (-A : (ZMod p)ˣ) * starRingEnd ℂ (χ B) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    have hneg : χ (-A : (ZMod p)ˣ) = χ (-1) * χ A := by
      rw [Units.val_neg, show -(A : ZMod p) = (-1 : ZMod p) * (A : ZMod p) by ring, map_mul]
    rw [hneg]; ring
  rw [hsplit, sum_primChars_mul_conj, sum_primChars_mul_conj]
  have hne : B ≠ -B := unit_neg_ne_self hp B
  by_cases h1 : A = B
  · subst h1
    have h2' : -A ≠ A := fun h ↦ hne (neg_eq_iff_eq_neg.mp h)
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      ite_eq_right_iff.mpr (fun h ↦ (h2' h).elim),
      ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    ring
  · by_cases h2 : A = -B
    · have h2' : -A = B := neg_eq_iff_eq_neg.mpr h2
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h2').elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h h2).elim)]
      ring
    · have h2' : -A ≠ B := fun h ↦ h2 (neg_eq_iff_eq_neg.mp h)
      rw [ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2' h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h1 h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (h2 h).elim)]
      ring

/-- Counterexample at $p = 3$ and $A = B = 1$ showing that the even-character orthogonality sum
equals $0 = \frac{1}{2}(3 - 3)$ rather than $\frac{1}{2}(3 - 2) = \frac{1}{2}$. -/
theorem orthogonality_even_paper_counterexample :
    ∑ χ ∈ evenPrimChars 3, χ (1 : (ZMod 3)ˣ) * starRingEnd ℂ (χ (1 : (ZMod 3)ˣ)) ≠
      (1 / 2 : ℂ) * ((3 : ℂ) - 2) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [sum_evenPrimChars_mul_conj (p := 3) (by decide)]
  norm_num

/-! ## Hyper-Kloosterman sums and parity-separated Gauss sum identities -/

/-- Identification of the order-$2$ hyper-Kloosterman sum modulo a prime $p$ with the classical
integer Kloosterman sum `Int.kloostermanSum 1 a p`. -/
theorem hyperKloostermanSum_two_eq_kloostermanSum {p : ℕ} [Fact p.Prime] (a : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) :
    AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) 2
      (Units.mk0 (a : ZMod p) (fun h ↦ ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h))) =
      Int.kloostermanSum 1 a p := by
  rw [AddChar.hyperKloostermanSum_two, AddChar.kloostermanSum_def, Int.kloostermanSum_def,
    AddChar.untwistedKloostermanSum_eq_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [ZMod.stdExpChar_eq_stdAddChar, Units.val_mk0, Int.cast_one]

private lemma stdAddChar_ne_one {p : ℕ} [Fact p.Prime] :
    (ZMod.stdAddChar (N := p)) ≠ 1 := by
  intro h
  have h1 : (ZMod.stdAddChar (N := p)) 1 = (ZMod.stdAddChar (N := p)) 0 := by
    rw [h]; simp
  have h01 : (1 : ZMod p) = 0 := ZMod.injective_stdAddChar h1
  exact one_ne_zero h01

private lemma sum_primChars_inv_mul_gaussSum_pow {p : ℕ} [Fact p.Prime]
    (u : (ZMod p)ˣ) (k : ℕ) :
    ∑ χ ∈ primChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k =
      ((p : ℂ) - 1) * AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k u -
        (-1 : ℂ) ^ k := by
  classical
  have h := AddChar.card_sub_one_mul_hyperKloostermanSum_eq_neg_one_pow_add
    (F := ZMod p) (stdAddChar_ne_one (p := p)) k u
  have hprim : Finset.univ.filter (· ≠ (1 : MulChar (ZMod p) ℂ)) = primChars p := by
    ext χ; simp
  rw [ZMod.card, hprim] at h
  exact eq_sub_of_add_eq' h.symm

private lemma star_gaussSum_eq {p : ℕ} [NeZero p] (χ : DirichletCharacter ℂ p) :
    starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) = χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by
  have h := gaussSum_inv_eq_conj χ (ZMod.stdAddChar (N := p))
  have hsq : χ (-1) * χ (-1) = 1 := by
    rw [← map_mul, neg_mul_neg, one_mul, map_one]
  calc
    starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)
      = (χ (-1) * χ (-1)) * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar) := by rw [hsq, one_mul]
    _ = χ (-1) * (χ (-1) * starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) := by ring
    _ = χ (-1) * gaussSum χ⁻¹ ZMod.stdAddChar := by rw [← h]

private lemma inv_char_neg_unit {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (u : (ZMod p)ˣ) :
    χ⁻¹ ((-u : (ZMod p)ˣ) : ZMod p) = χ (-1) * χ⁻¹ (u : ZMod p) := by
  rw [Units.val_neg, show -(u : ZMod p) = (-1 : ZMod p) * (u : ZMod p) by ring, map_mul,
    MulChar.inv_apply', inv_neg, inv_one]

private lemma sum_evenPrimChars_inv_mul_gaussSum_pow {p : ℕ} [Fact p.Prime]
    (u : (ZMod p)ˣ) (k : ℕ) :
    ∑ χ ∈ evenPrimChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k =
      ((p : ℂ) - 1) / 2 *
        (AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k u +
          AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k (-u)) +
        (-1 : ℂ) ^ (k + 1) := by
  rw [sum_evenPrimChars_eq_half]
  have hsplit :
      ∑ χ ∈ primChars p, (1 + χ (-1)) * (χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k) =
        (∑ χ ∈ primChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k) +
          ∑ χ ∈ primChars p, χ⁻¹ ((-u : (ZMod p)ˣ) : ZMod p) *
            (gaussSum χ ZMod.stdAddChar) ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inv_char_neg_unit]
    ring
  rw [hsplit, sum_primChars_inv_mul_gaussSum_pow, sum_primChars_inv_mul_gaussSum_pow, pow_succ]
  ring

private lemma sum_oddPrimChars_inv_mul_gaussSum_pow {p : ℕ} [Fact p.Prime]
    (u : (ZMod p)ˣ) (k : ℕ) :
    ∑ χ ∈ oddPrimChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k =
      ((p : ℂ) - 1) / 2 *
        (AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k u -
          AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k (-u)) := by
  rw [sum_oddPrimChars_eq_half]
  have hsplit :
      ∑ χ ∈ primChars p, (1 - χ (-1)) * (χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k) =
        (∑ χ ∈ primChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k) -
          ∑ χ ∈ primChars p, χ⁻¹ ((-u : (ZMod p)ˣ) : ZMod p) *
            (gaussSum χ ZMod.stdAddChar) ^ k := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [inv_char_neg_unit]
    ring
  rw [hsplit, sum_primChars_inv_mul_gaussSum_pow, sum_primChars_inv_mul_gaussSum_pow]
  ring

/-- Parity-separated character sum over even primitive characters weighted by the $k$-th power of
the conjugate Gauss sum, expressed via hyper-Kloosterman sums. -/
theorem sum_evenPrimChars_mul_conj_gaussSum_pow {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) (k : ℕ) :
    ∑ χ ∈ evenPrimChars p, χ u * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ k =
      ((p : ℂ) - 1) / 2 *
        (AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k u +
          AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k (-u)) +
        (-1 : ℂ) ^ (k + 1) := by
  have hrewrite :
      ∑ χ ∈ evenPrimChars p, χ u * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ k =
        ∑ χ ∈ evenPrimChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k := by
    refine Finset.sum_bij (fun χ _ ↦ χ⁻¹)
      (fun χ hχ ↦ mem_evenPrimChars.mpr ⟨inv_ne_one.mpr (mem_evenPrimChars.mp hχ).1,
        (even_inv_iff χ).mpr (mem_evenPrimChars.mp hχ).2⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun χ hχ ↦ ⟨χ⁻¹, mem_evenPrimChars.mpr ⟨inv_ne_one.mpr (mem_evenPrimChars.mp hχ).1,
        (even_inv_iff χ).mpr (mem_evenPrimChars.mp hχ).2⟩, inv_inv χ⟩)
      (fun χ hχ ↦ ?_)
    have hev : χ (-1) = 1 := (mem_evenPrimChars.mp hχ).2
    rw [inv_inv, star_gaussSum_eq, hev, one_mul]
  rw [hrewrite, sum_evenPrimChars_inv_mul_gaussSum_pow]

/-- Parity-separated character sum over odd primitive characters weighted by the $k$-th power of
the conjugate Gauss sum, expressed via hyper-Kloosterman sums. -/
theorem sum_oddPrimChars_mul_conj_gaussSum_pow {p : ℕ} [Fact p.Prime] (u : (ZMod p)ˣ) (k : ℕ) :
    ∑ χ ∈ oddPrimChars p, χ u * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ k =
      (-1 : ℂ) ^ k * (((p : ℂ) - 1) / 2) *
        (AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k u -
          AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := p)) k (-u)) := by
  have hrewrite :
      ∑ χ ∈ oddPrimChars p, χ u * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ k =
        (-1 : ℂ) ^ k *
          ∑ χ ∈ oddPrimChars p, χ⁻¹ (u : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ k := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun χ _ ↦ χ⁻¹)
      (fun χ hχ ↦ mem_oddPrimChars.mpr ⟨inv_ne_one.mpr (mem_oddPrimChars.mp hχ).1,
        (odd_inv_iff χ).mpr (mem_oddPrimChars.mp hχ).2⟩)
      (fun _ _ _ _ h ↦ inv_injective h)
      (fun χ hχ ↦ ⟨χ⁻¹, mem_oddPrimChars.mpr ⟨inv_ne_one.mpr (mem_oddPrimChars.mp hχ).1,
        (odd_inv_iff χ).mpr (mem_oddPrimChars.mp hχ).2⟩, inv_inv χ⟩)
      (fun χ hχ ↦ ?_)
    have hodd : χ (-1) = -1 := (mem_oddPrimChars.mp hχ).2
    rw [inv_inv, star_gaussSum_eq, hodd, mul_pow]
    ring
  rw [hrewrite, sum_oddPrimChars_inv_mul_gaussSum_pow]
  ring

private lemma sum_stdAddChar_zmod_three :
    ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (2 : ZMod 3) = -1 := by
  have hsum : ∑ x : ZMod 3, ZMod.stdAddChar x = 0 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact AddChar.sum_eq_zero_of_ne_one (stdAddChar_ne_one (p := 3))
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0_mem : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  rw [huniv, Finset.sum_insert h0_mem, Finset.sum_pair h12, AddChar.map_zero_eq_one] at hsum
  linear_combination hsum

private lemma hyperKloostermanSum_zmod_three_two_one :
    AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 2 1 = -1 := by
  rw [AddChar.hyperKloostermanSum_two, AddChar.kloostermanSum_def]
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)]
  have h1 : (1 : ZMod 3) * ((1 : (ZMod 3)ˣ) : ZMod 3) +
      ((1 : (ZMod 3)ˣ) : ZMod 3) * (((1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 2 := by decide
  have h2 : (1 : ZMod 3) * (((-1 : (ZMod 3)ˣ)) : ZMod 3) +
      ((1 : (ZMod 3)ˣ) : ZMod 3) * ((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3) = 1 := by decide
  rw [h1, h2, add_comm]
  exact sum_stdAddChar_zmod_three

private lemma hyperKloostermanSum_zmod_three_two_neg_one :
    AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 2 (-1) = 2 := by
  rw [AddChar.hyperKloostermanSum_two, AddChar.kloostermanSum_def]
  have huniv : (Finset.univ : Finset (ZMod 3)ˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : (ZMod 3)ˣ) ≠ -1)]
  have h1 : (1 : ZMod 3) * ((1 : (ZMod 3)ˣ) : ZMod 3) +
      (((-1 : (ZMod 3)ˣ)) : ZMod 3) * (((1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 0 := by decide
  have h2 : (1 : ZMod 3) * (((-1 : (ZMod 3)ˣ)) : ZMod 3) +
      (((-1 : (ZMod 3)ˣ)) : ZMod 3) * ((((-1 : (ZMod 3)ˣ)⁻¹ : (ZMod 3)ˣ)) : ZMod 3) = 0 := by
    decide
  rw [h1, h2, AddChar.map_zero_eq_one]
  norm_num

/-- Counterexample at $p = 3$, $k = 2$, $u = 1$ refuting the preprint's even hyper-Kloosterman
identity: the left-hand side is $0$ whereas $\frac{3 - 2}{2}\,\mathrm{Kl}_2(1, 3) + (-1)^3
= -\frac{3}{2}$. -/
theorem genKloos_even_paper_counterexample :
    ∑ χ ∈ evenPrimChars 3,
      χ (1 : (ZMod 3)ˣ) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 ≠
      ((3 : ℂ) - 2) / 2 * AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 2 1 +
        (-1 : ℂ) ^ (2 + 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [sum_evenPrimChars_mul_conj_gaussSum_pow, hyperKloostermanSum_zmod_three_two_one,
    hyperKloostermanSum_zmod_three_two_neg_one]
  norm_num

/-- Counterexample at $p = 3$, $k = 2$, $u = 1$ refuting the preprint's odd hyper-Kloosterman
identity: the left-hand side is $-3$ whereas
$\frac{3 - 1}{2}(\mathrm{Kl}_2(1, 3) + \mathrm{Kl}_2(-1, 3)) + (-1)^2 = 2$. -/
theorem genKloos_odd_paper_counterexample :
    ∑ χ ∈ oddPrimChars 3,
      χ (1 : (ZMod 3)ˣ) * (starRingEnd ℂ (gaussSum χ ZMod.stdAddChar)) ^ 2 ≠
      ((3 : ℂ) - 1) / 2 *
        (AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 2 1 +
          AddChar.hyperKloostermanSum (ZMod.stdAddChar (N := 3)) 2 (-1)) +
        (-1 : ℂ) ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [sum_oddPrimChars_mul_conj_gaussSum_pow, hyperKloostermanSum_zmod_three_two_one,
    hyperKloostermanSum_zmod_three_two_neg_one]
  norm_num

/-! ## Parity-separated linear Gauss sum identities -/

private lemma char_mul_conj_mul_eq_inv {p : ℕ} [Fact p.Prime]
    (χ : DirichletCharacter ℂ p) (a m n : (ZMod p)ˣ) :
    χ n * starRingEnd ℂ (χ (a * m)) = χ⁻¹ ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) := by
  have hn : χ⁻¹ ((n⁻¹ : (ZMod p)ˣ) : ZMod p) = χ n := by
    rw [MulChar.inv_apply', Units.val_inv_eq_inv_val, inv_inv]
  calc
    χ n * starRingEnd ℂ (χ (a * m))
      = χ n * χ⁻¹ ((a * m : (ZMod p)ˣ) : ZMod p) := by
        rw [conj_char_apply, Units.val_mul]
    _ = χ⁻¹ ((a * m : (ZMod p)ˣ) : ZMod p) * χ⁻¹ ((n⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [hn, mul_comm]
    _ = χ⁻¹ ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) := by
        rw [← map_mul, ← Units.val_mul]

/-- Parity-separated sum over even primitive characters weighted by $\tau(\chi)$. -/
theorem sum_evenPrimChars_mul_gaussSum {p : ℕ} [Fact p.Prime] (a m n : (ZMod p)ˣ) :
    ∑ χ ∈ evenPrimChars p, χ n * starRingEnd ℂ (χ (a * m)) * gaussSum χ ZMod.stdAddChar =
      ((p : ℂ) - 1) / 2 *
        (ZMod.stdAddChar ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) +
          ZMod.stdAddChar (-((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p))) + 1 := by
  have hterm (χ : DirichletCharacter ℂ p) :
      χ n * starRingEnd ℂ (χ (a * m)) * gaussSum χ ZMod.stdAddChar =
        χ⁻¹ ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ 1 := by
    rw [char_mul_conj_mul_eq_inv, pow_one]
  simp_rw [hterm]
  rw [sum_evenPrimChars_inv_mul_gaussSum_pow, AddChar.hyperKloostermanSum_one,
    AddChar.hyperKloostermanSum_one, Units.val_neg]
  ring

/-- Parity-separated sum over odd primitive characters weighted by $\tau(\chi)$. -/
theorem sum_oddPrimChars_mul_gaussSum {p : ℕ} [Fact p.Prime] (a m n : (ZMod p)ˣ) :
    ∑ χ ∈ oddPrimChars p, χ n * starRingEnd ℂ (χ (a * m)) * gaussSum χ ZMod.stdAddChar =
      ((p : ℂ) - 1) / 2 *
        (ZMod.stdAddChar ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) -
          ZMod.stdAddChar (-((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p))) := by
  have hterm (χ : DirichletCharacter ℂ p) :
      χ n * starRingEnd ℂ (χ (a * m)) * gaussSum χ ZMod.stdAddChar =
        χ⁻¹ ((a * m * n⁻¹ : (ZMod p)ˣ) : ZMod p) * (gaussSum χ ZMod.stdAddChar) ^ 1 := by
    rw [char_mul_conj_mul_eq_inv, pow_one]
  simp_rw [hterm]
  rw [sum_oddPrimChars_inv_mul_gaussSum_pow, AddChar.hyperKloostermanSum_one,
    AddChar.hyperKloostermanSum_one, Units.val_neg]

/-- Counterexample at $p = 3$ and $a = m = n = 1$ refuting the preprint's even linear Gauss sum
identity: the left-hand side vanishes whereas $\frac{3 - 4}{2} e_3(1) - 1 \ne 0$. -/
theorem lem13_even_paper_counterexample :
    ∑ χ ∈ evenPrimChars 3,
      χ (1 : (ZMod 3)ˣ) * starRingEnd ℂ (χ ((1 : (ZMod 3)ˣ) * (1 : (ZMod 3)ˣ))) *
        gaussSum χ ZMod.stdAddChar ≠
      ((3 : ℂ) - 4) / 2 * ZMod.stdAddChar (1 : ZMod 3) - 1 := by
  have hneg1 : (-(1 : ZMod 3)) = (2 : ZMod 3) := by decide
  have hunit : (((1 : (ZMod 3)ˣ) * 1 * 1⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by decide
  have hsum :
      ∑ χ ∈ evenPrimChars 3,
        χ (1 : (ZMod 3)ˣ) * starRingEnd ℂ (χ ((1 : (ZMod 3)ˣ) * (1 : (ZMod 3)ˣ))) *
          gaussSum χ ZMod.stdAddChar =
        ((3 : ℂ) - 1) / 2 * (ZMod.stdAddChar (1 : ZMod 3) + ZMod.stdAddChar (-(1 : ZMod 3))) +
          1 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simpa [hunit] using sum_evenPrimChars_mul_gaussSum (1 : (ZMod 3)ˣ) 1 1
  rw [hsum, hneg1, sum_stdAddChar_zmod_three]
  intro heq
  have hval : ZMod.stdAddChar (1 : ZMod 3) = -2 := by
    linear_combination 2 * heq
  have hnorm : ‖ZMod.stdAddChar (1 : ZMod 3)‖ = 1 := by
    rw [← ZMod.stdExpChar_eq_stdAddChar]
    exact ZMod.norm_stdExpChar 3 1
  rw [hval] at hnorm
  norm_num at hnorm

/-- Counterexample at $p = 3$ and $a = m = n = 1$ refuting the preprint's odd linear Gauss sum
identity: the left-hand side is $e_3(1) - e_3(-1)$ whereas $\frac{3 - 1}{2} e_3(1) = e_3(1)$. -/
theorem lem13_odd_paper_counterexample :
    ∑ χ ∈ oddPrimChars 3,
      χ (1 : (ZMod 3)ˣ) * starRingEnd ℂ (χ ((1 : (ZMod 3)ˣ) * (1 : (ZMod 3)ˣ))) *
        gaussSum χ ZMod.stdAddChar ≠
      ((3 : ℂ) - 1) / 2 * ZMod.stdAddChar (1 : ZMod 3) := by
  have hunit : (((1 : (ZMod 3)ˣ) * 1 * 1⁻¹ : (ZMod 3)ˣ) : ZMod 3) = 1 := by decide
  have hsum :
      ∑ χ ∈ oddPrimChars 3,
        χ (1 : (ZMod 3)ˣ) * starRingEnd ℂ (χ ((1 : (ZMod 3)ˣ) * (1 : (ZMod 3)ˣ))) *
          gaussSum χ ZMod.stdAddChar =
        ((3 : ℂ) - 1) / 2 *
          (ZMod.stdAddChar (1 : ZMod 3) - ZMod.stdAddChar (-(1 : ZMod 3))) := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    simpa [hunit] using sum_oddPrimChars_mul_gaussSum (1 : (ZMod 3)ˣ) 1 1
  rw [hsum]
  intro heq
  have hzero : ZMod.stdAddChar (-(1 : ZMod 3)) = 0 := by
    linear_combination -heq
  have hnorm : ‖ZMod.stdAddChar (-(1 : ZMod 3))‖ = 1 := by
    rw [← ZMod.stdExpChar_eq_stdAddChar]
    exact ZMod.norm_stdExpChar 3 (-1)
  rw [hzero] at hnorm
  norm_num at hnorm

/-! ## Mellin inversion for compactly supported smooth weights -/

private lemma mellinConvergent_of_support_Icc {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2) (s : ℂ) :
    MellinConvergent W s := by
  have hcont_on : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • W t) (Set.Icc 1 2) := by
    have hpow : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Set.Icc 1 2) := by
      refine ContinuousOn.cpow_const (Complex.continuous_ofReal.continuousOn) fun t ht ↦ ?_
      left
      rw [Complex.ofReal_re]
      exact lt_of_lt_of_le zero_lt_one ht.1
    exact hpow.mul hW_cont.continuousOn
  have hint_icc : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • W t) (Set.Icc 1 2) volume :=
    hcont_on.integrableOn_Icc
  have hsupp : Function.support (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • W t) ⊆ Set.Icc 1 2 := by
    intro t ht
    apply hW_supp
    intro hW0
    exact ht (by simp [hW0])
  have hint_all : Integrable (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) • W t) volume :=
    (integrableOn_iff_integrable_of_support_subset hsupp).mp hint_icc
  exact hint_all.integrableOn

private lemma continuous_mellin_vertical {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2) (σ : ℝ) :
    Continuous (fun t : ℝ ↦ mellin W ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  unfold mellin
  have hbound_int :
      Integrable (fun x : ℝ ↦ ‖(x : ℂ) ^ ((σ : ℂ) - 1) • W x‖) (volume.restrict (Set.Ioi 0)) :=
    (mellinConvergent_of_support_Icc hW_cont hW_supp σ).norm
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x : ℝ ↦ ‖(x : ℂ) ^ ((σ : ℂ) - 1) • W x‖) ?_ ?_ hbound_int ?_
  · intro t
    exact (mellinConvergent_of_support_Icc hW_cont hW_supp ((σ : ℂ) + (t : ℂ) * Complex.I)).1
  · intro t
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := hx
    simp only [smul_eq_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : ((σ : ℂ) + (t : ℂ) * Complex.I - 1).re = ((σ : ℂ) - 1).re := by simp
    rw [hre]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have hpow : Continuous (fun t : ℝ ↦ (x : ℂ) ^ ((σ : ℂ) + (t : ℂ) * Complex.I - 1)) :=
      Continuous.const_cpow (by fun_prop) (.inl hx0)
    exact hpow.mul continuous_const

private lemma verticalIntegrable_mellin_weight {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2)
    (hW_dec : ∀ (A : ℝ), 0 < A → ∀ (ℓ : ℕ), ∃ C > 0, ∀ s : ℂ, |s.re| ≤ A →
      ‖mellin W s‖ ≤ C / (1 + |s.im|) ^ ℓ)
    (σ : ℝ) : Complex.VerticalIntegrable (mellin W) σ := by
  obtain ⟨C, hC_pos, hC⟩ := hW_dec (|σ| + 1) (by positivity) 2
  have hdom : Integrable (fun t : ℝ ↦ C * (1 + t ^ 2)⁻¹) volume :=
    integrable_inv_one_add_sq.const_mul C
  refine hdom.mono' (continuous_mellin_vertical hW_cont hW_supp σ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hre : |((σ : ℂ) + (t : ℂ) * Complex.I).re| ≤ |σ| + 1 := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
    linarith
  have hle := hC ((σ : ℂ) + (t : ℂ) * Complex.I) hre
  have him : ((σ : ℂ) + (t : ℂ) * Complex.I).im = t := by simp
  rw [him] at hle
  refine hle.trans ?_
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_abs t, abs_nonneg t]

/-- Mellin inversion for a continuous weight supported on $[1, 2]$ whose Mellin transform decays
rapidly on vertical strips. -/
theorem mellin_inversion_weight {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2)
    (hW_dec : ∀ (A : ℝ), 0 < A → ∀ (ℓ : ℕ), ∃ C > 0, ∀ s : ℂ, |s.re| ≤ A →
      ‖mellin W s‖ ≤ C / (1 + |s.im|) ^ ℓ)
    {σ : ℝ} {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n) :
    W ((n : ℝ) / X) = mellinInv σ (mellin W) ((n : ℝ) / X) := by
  have hx : 0 < (n : ℝ) / X := div_pos (by exact_mod_cast hn) hX
  exact (mellinInv_mellin_eq σ W hx (mellinConvergent_of_support_Icc hW_cont hW_supp σ)
    (verticalIntegrable_mellin_weight hW_cont hW_supp hW_dec σ) hW_cont.continuousAt).symm

/-- Explicit vertical-line integral form of Mellin inversion for a compactly supported weight
with rapid vertical decay. -/
theorem mellin_inversion_weight_integral {W : ℝ → ℂ} (hW_cont : Continuous W)
    (hW_supp : Function.support W ⊆ Set.Icc (1 : ℝ) 2)
    (hW_dec : ∀ (A : ℝ), 0 < A → ∀ (ℓ : ℕ), ∃ C > 0, ∀ s : ℂ, |s.re| ≤ A →
      ‖mellin W s‖ ≤ C / (1 + |s.im|) ^ ℓ)
    {σ : ℝ} {X : ℝ} (hX : 0 < X) {n : ℕ} (hn : 1 ≤ n) :
    W ((n : ℝ) / X) =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t : ℝ, mellin W ((σ : ℂ) + (t : ℂ) * Complex.I) *
          (((n : ℝ) / X : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))) := by
  rw [mellin_inversion_weight hW_cont hW_supp hW_dec hX hn (σ := σ), mellinInv]
  rw [Complex.real_smul]
  push_cast
  rw [one_div]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  simp only [smul_eq_mul]
  ring

end Papers.arxiv_2303_08093

end
