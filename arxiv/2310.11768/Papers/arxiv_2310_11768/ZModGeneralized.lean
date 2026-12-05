module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Param Parekh, Paavan Parekh, Sourav Deb,
   Manish K Gupta, "On the Classification of Weierstrass Elliptic Curves over $\mathbb{Z}_n$",
   arXiv:2310.11768 (v2), https://arxiv.org/abs/2310.11768v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_11768.FiniteFieldGeneralized
public import Papers.arxiv_2310_11768.ZModReduced
public import Papers.arxiv_2310_11768.ZModTwoThreeAut
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.QuotientRing

import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Classification of Generalized Weierstrass Elliptic Curves over $\mathbb{Z}_n$

This module formalizes the curve counts, orbit sizes, and isomorphism class counts for
generalized Weierstrass elliptic curves over $\mathbb{Z}_n$ and $\mathbb{Z}_{p^m}$ under
standard Lean axioms, proving all six cases of the generalized isomorphism class count over
$\mathbb{Z}_n$ unconditionally.

## Main declarations

- `numGeneralizedCurves_zmod_prime_pow_eq_sub`, `numGeneralizedCurves_zmod_prime_pow`,
  `numGeneralizedCurves_zmod_eq_prod_and_totient_pow_five`,
  `numGeneralizedCurves_zmod_eq_totient_pow_five`: $N_G(\mathbb{Z}_{p^m}) = \Phi(p^{5m})$ and
  $N_G(\mathbb{Z}_n) = \prod_i N_G(\mathbb{Z}_{p_i^{m_i}}) = \Phi(n^5)$ for every $n \ge 1$.
- `numGeneralizedCurves_zmod_mul_of_coprime`, `numGeneralizedClasses_zmod_mul_of_coprime`:
  binary CRT multiplicativity for $N_G(\mathbb{Z}_{ab})$ and $C_G(\mathbb{Z}_{ab})$.
- `numIsomGeneralizedCurves_zmod_eq`: orbit size formula $\Phi(n^4) / |\mathrm{Aut}(W)|$.
- `numGeneralizedClasses_zmod_eq_numReducedClasses_of_coprime_six`,
  `numGeneralizedClasses_zmod_prime_pow_of_coprime_six`, `numGeneralizedClasses_zmod_two`,
  `numGeneralizedClasses_zmod_two_pow`, `numGeneralizedClasses_zmod_three`,
  `numGeneralizedClasses_zmod_three_pow`, `numGeneralizedClasses_zmod_prime_pow`: prime-power
  formulas for $C_G(\mathbb{Z}_{p^m})$ covering all primes $p$ and exponents $m \ge 1$, together
  with the coprime-to-6 identification $C_G(\mathbb{Z}_n) = C_R(\mathbb{Z}_n)$.
- `numGeneralizedClasses_zmod_eq_prod_primeFactors_of_squarefree`,
  `numGeneralizedClasses_zmod_eq_prod_formula_of_squarefree`,
  `numGeneralizedClasses_zmod_eq_prod_formula`: closed product formulas for $C_G(\mathbb{Z}_n)$
  over squarefree and arbitrary nonzero moduli $n$.

## Source correspondence

- `main-25July.tex` (`arXiv:2310.11768v2`):
  - Theorem  (`1823-1843`): `numGeneralizedCurves_zmod_prime_pow_eq_sub`,
    `numGeneralizedCurves_zmod_prime_pow`.
  - Theorem  (`1845-1851`): `numGeneralizedCurves_zmod_eq_prod_and_totient_pow_five`,
    `numGeneralizedCurves_zmod_eq_totient_pow_five`.
  - Theorem  (`1854-1862`): `numIsomGeneralizedCurves_zmod_eq`.
  - Open Problem  (`1864-1881`, Cases 1–6):
    - Case 1 ($n = p$): `FiniteFieldGeneralized.numGeneralizedClasses_zmod_prime`.
    - Case 2 ($n = p^m$, $\gcd(p,6) = 1$): `numGeneralizedClasses_zmod_prime_pow_of_coprime_six`,
      `numGeneralizedClasses_zmod_eq_numReducedClasses_of_coprime_six`.
    - Case 3 ($n = 2^m$): `numGeneralizedClasses_zmod_two`,
      `numGeneralizedClasses_zmod_two_pow`.
    - Case 4 ($n = 3^m$): `numGeneralizedClasses_zmod_three`,
      `numGeneralizedClasses_zmod_three_pow`.
    - Case 5 (squarefree $n$): `numGeneralizedClasses_zmod_eq_prod_primeFactors_of_squarefree`,
      `numGeneralizedClasses_zmod_eq_prod_formula_of_squarefree`,
      `numGeneralizedClasses_zmod_prod_primes`.
    - Case 6 (arbitrary $n \ge 1$): `numGeneralizedClasses_zmod_prime_pow`,
      `numGeneralizedClasses_zmod_eq_prod_formula`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_11768

open WeierstrassCurve

section ZModHelpers

private lemma dvd_pow_self_pos {p m : ℕ} (hm : 1 ≤ m) : p ∣ p ^ m := dvd_pow_self p (by omega)

private lemma natCard_units_zmod {n : ℕ} [NeZero n] : Nat.card (ZMod n)ˣ = Nat.totient n := by
  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]

private lemma isUnit_zmod_prime_pow_iff_castHom {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m)
    (x : ZMod (p ^ m)) : IsUnit x ↔ IsUnit (ZMod.castHom (dvd_pow_self_pos hm) (ZMod p) x) := by
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  rw [← ZMod.natCast_zmod_val x, map_natCast, ZMod.isUnit_iff_coprime, ZMod.isUnit_iff_coprime,
    Nat.coprime_pow_right_iff (by omega)]

private noncomputable def addMonoidHomEquivProdKer {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : A ≃ B × f.ker where
  toFun a := (f a, ⟨a - Classical.choose (hf (f a)), by
    rw [AddMonoidHom.mem_ker, map_sub, Classical.choose_spec (hf (f a)), sub_self]⟩)
  invFun p := Classical.choose (hf p.1) + p.2.1
  left_inv _ := add_sub_cancel _ _
  right_inv p := by
    have hfb : f (Classical.choose (hf p.1) + p.2.1) = p.1 := by
      rw [map_add, AddMonoidHom.mem_ker.mp p.2.2, add_zero, Classical.choose_spec (hf p.1)]
    exact Prod.ext hfb (Subtype.ext (by dsimp only; rw [hfb]; exact add_sub_cancel_left _ _))

private lemma natCard_ker_castHom_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    Nat.card (ZMod.castHom (dvd_pow_self_pos hm) (ZMod p)).toAddMonoidHom.ker = p ^ (m - 1) := by
  let h := dvd_pow_self_pos (p := p) hm
  have hcard := Nat.card_congr (addMonoidHomEquivProdKer
    (ZMod.castHom h (ZMod p)).toAddMonoidHom (ZMod.castHom_surjective h))
  have : NeZero (p ^ m) := ⟨pow_ne_zero m hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  rw [Nat.card_prod, Nat.card_eq_fintype_card, ZMod.card, Nat.card_eq_fintype_card, ZMod.card]
    at hcard
  exact (Nat.mul_left_cancel hp.pos ((by rw [← pow_succ', Nat.sub_add_cancel hm] :
    p ^ m = p * p ^ (m - 1)).symm.trans hcard)).symm

private lemma isUnit_dvd_of_coprime {n : ℕ} (d : ℕ) (hn : Nat.Coprime n 6) (hd : d ∣ 6) :
    IsUnit (d : ZMod n) :=
  (ZMod.isUnit_iff_coprime d n).mpr (hn.coprime_dvd_right hd).symm

private lemma gt_three_of_prime_of_coprime_six {p : ℕ} (hp : p.Prime) (hcop : Nat.Coprime p 6) :
    3 < p := by
  have := hp.two_le
  by_contra h
  rcases (by omega : p = 2 ∨ p = 3) with rfl | rfl <;> exact absurd hcop (by decide)

private lemma factorization_eq_one_of_squarefree {n p : ℕ} (hn0 : n ≠ 0) (hsq : Squarefree n)
    (hp : p ∈ n.primeFactors) : n.factorization p = 1 := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  by_contra hne
  exact hpp.ne_one (Nat.isUnit_iff.mp (hsq p (sq p ▸
    ((hpp.pow_dvd_iff_le_factorization hn0).mpr (by omega)))))

/-- Binary CRT multiplicativity for $N_G(\mathbb{Z}_{a b})$ when `a.Coprime b`. -/
theorem numGeneralizedCurves_zmod_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hab : Nat.Coprime a b) :
    numGeneralizedCurves (ZMod (a * b)) =
      numGeneralizedCurves (ZMod a) * numGeneralizedCurves (ZMod b) := by
  have : ∀ i : Fin 2, NeZero (![a, b] i) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have h := numGeneralizedCurves_zmod_prod ![a, b] fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
  rwa [Fin.prod_univ_two, Fin.prod_univ_two] at h

/-- Binary CRT multiplicativity for $C_G(\mathbb{Z}_{a b})$ when `a.Coprime b`. -/
theorem numGeneralizedClasses_zmod_mul_of_coprime {a b : ℕ} [NeZero a] [NeZero b]
    (hab : Nat.Coprime a b) :
    numGeneralizedClasses (ZMod (a * b)) =
      numGeneralizedClasses (ZMod a) * numGeneralizedClasses (ZMod b) := by
  have : ∀ i : Fin 2, NeZero (![a, b] i) := Fin.forall_fin_two.mpr ⟨‹_›, ‹_›⟩
  have h := numGeneralizedClasses_zmod_prod ![a, b] fun i j hij => by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact hab | exact hab.symm
  rwa [Fin.prod_univ_two, Fin.prod_univ_two] at h

end ZModHelpers

section GeneralizedCurvesCount

/-- For any prime `p` and `m ≥ 1`,
`numGeneralizedCurves (ZMod (p ^ m)) = p ^ (5 * m) - p ^ (5 * m - 1)`. -/
theorem numGeneralizedCurves_zmod_prime_pow_eq_sub {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    numGeneralizedCurves (ZMod (p ^ m)) = p ^ (5 * m) - p ^ (5 * m - 1) := by
  let h := dvd_pow_self_pos (p := p) hm
  let π : ZMod (p ^ m) →+* ZMod p := ZMod.castHom h (ZMod p)
  let e1 := addMonoidHomEquivProdKer π.toAddMonoidHom (ZMod.castHom_surjective h)
  let K := π.toAddMonoidHom.ker
  let eCurve : WeierstrassCurve (ZMod (p ^ m)) ≃
      WeierstrassCurve (ZMod p) × K × K × K × K × K :=
    ⟨fun W => (W.map π, (e1 W.a₁).2, (e1 W.a₂).2, (e1 W.a₃).2, (e1 W.a₄).2, (e1 W.a₆).2),
     fun x => ⟨e1.symm (x.1.a₁, x.2.1), e1.symm (x.1.a₂, x.2.2.1),
       e1.symm (x.1.a₃, x.2.2.2.1), e1.symm (x.1.a₄, x.2.2.2.2.1),
       e1.symm (x.1.a₆, x.2.2.2.2.2)⟩,
     fun W => by
       ext <;> simp [e1, WeierstrassCurve.map, addMonoidHomEquivProdKer],
     fun x => by
       rcases x with ⟨⟨a₁, a₂, a₃, a₄, a₆⟩, k₁, k₂, k₃, k₄, k₆⟩
       have h1 : e1 (e1.symm (a₁, k₁)) = (a₁, k₁) := e1.apply_symm_apply _
       have h2 : e1 (e1.symm (a₂, k₂)) = (a₂, k₂) := e1.apply_symm_apply _
       have h3 : e1 (e1.symm (a₃, k₃)) = (a₃, k₃) := e1.apply_symm_apply _
       have h4 : e1 (e1.symm (a₄, k₄)) = (a₄, k₄) := e1.apply_symm_apply _
       have h6 : e1 (e1.symm (a₆, k₆)) = (a₆, k₆) := e1.apply_symm_apply _
       have h1' : π (e1.symm (a₁, k₁)) = a₁ := congrArg Prod.fst h1
       have h2' : π (e1.symm (a₂, k₂)) = a₂ := congrArg Prod.fst h2
       have h3' : π (e1.symm (a₃, k₃)) = a₃ := congrArg Prod.fst h3
       have h4' : π (e1.symm (a₄, k₄)) = a₄ := congrArg Prod.fst h4
       have h6' : π (e1.symm (a₆, k₆)) = a₆ := congrArg Prod.fst h6
       have hk1 : (e1 (e1.symm (a₁, k₁))).2 = k₁ := congrArg Prod.snd h1
       have hk2 : (e1 (e1.symm (a₂, k₂))).2 = k₂ := congrArg Prod.snd h2
       have hk3 : (e1 (e1.symm (a₃, k₃))).2 = k₃ := congrArg Prod.snd h3
       have hk4 : (e1 (e1.symm (a₄, k₄))).2 = k₄ := congrArg Prod.snd h4
       have hk6 : (e1 (e1.symm (a₆, k₆))).2 = k₆ := congrArg Prod.snd h6
       refine Prod.ext (by ext <;> [exact h1'; exact h2'; exact h3'; exact h4'; exact h6']) ?_
       exact Prod.ext hk1 (Prod.ext hk2 (Prod.ext hk3 (Prod.ext hk4 hk6)))⟩
  have hell : ∀ W : WeierstrassCurve (ZMod (p ^ m)),
      W.IsElliptic ↔ (eCurve W).1.IsElliptic := fun W => by
    change W.IsElliptic ↔ (W.map π).IsElliptic
    rw [WeierstrassCurve.isElliptic_iff, WeierstrassCurve.isElliptic_iff, map_Δ,
      isUnit_zmod_prime_pow_iff_castHom hp hm]
  let eSub : { W : WeierstrassCurve (ZMod (p ^ m)) // W.IsElliptic } ≃
      { W₀ : WeierstrassCurve (ZMod p) // W₀.IsElliptic } × (K × K × K × K × K) :=
    ⟨fun W => (⟨(eCurve W.1).1, (hell W.1).mp W.2⟩, (eCurve W.1).2),
     fun x => ⟨eCurve.symm (x.1.1, x.2), (hell _).mpr (by
       rw [eCurve.apply_symm_apply]; exact x.1.2)⟩,
     fun W => Subtype.ext (eCurve.symm_apply_apply W.1),
     fun ⟨⟨_, _⟩, _⟩ => by simp⟩
  rw [numGeneralizedCurves_def, Nat.card_congr eSub, Nat.card_prod, Nat.card_prod,
    Nat.card_prod, Nat.card_prod, Nat.card_prod, ← numGeneralizedCurves_def,
    numGeneralizedCurves_zmod_prime hp, natCard_ker_castHom_prime_pow hp hm]
  have hp45 : p ^ 4 ≤ p ^ 5 := Nat.pow_le_pow_right hp.pos (by decide)
  have hpow1 : p ^ 5 * (p ^ (m - 1) * (p ^ (m - 1) * (p ^ (m - 1) *
      (p ^ (m - 1) * p ^ (m - 1))))) = p ^ (5 * m) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  have hpow2 : p ^ 4 * (p ^ (m - 1) * (p ^ (m - 1) * (p ^ (m - 1) *
      (p ^ (m - 1) * p ^ (m - 1))))) = p ^ (5 * m - 1) := by
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]
    congr 1; omega
  rw [Nat.sub_mul, hpow1, hpow2]

/-- For any prime `p` and `m ≥ 1`,
`numGeneralizedCurves (ZMod (p ^ m)) = Nat.totient (p ^ (5 * m))`. -/
theorem numGeneralizedCurves_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    numGeneralizedCurves (ZMod (p ^ m)) = Nat.totient (p ^ (5 * m)) := by
  rw [numGeneralizedCurves_zmod_prime_pow_eq_sub hp hm,
    Nat.totient_prime_pow hp (by omega : 0 < 5 * m)]
  have hpow : p ^ (5 * m) = p ^ (5 * m - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  rw [hpow]
  zify [Nat.le_mul_of_pos_right (p ^ (5 * m - 1)) hp.pos, hp.one_lt.le]
  ring

/-- For every nonzero `n : ℕ`, `numGeneralizedCurves (ZMod n) = Nat.totient (n ^ 5)`. -/
theorem numGeneralizedCurves_zmod_eq_totient_pow_five (n : ℕ) [NeZero n] :
    numGeneralizedCurves (ZMod n) = Nat.totient (n ^ 5) := by
  have hn0 : n ≠ 0 := NeZero.ne n
  rw [numGeneralizedCurves_zmod_eq_prod_primeFactors hn0,
    Nat.totient_eq_prod_factorization (pow_ne_zero 5 hn0),
    Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow n (by decide : 5 ≠ 0)]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  have hpos := hpp.factorization_pos_of_dvd hn0 hdvd
  rw [numGeneralizedCurves_zmod_prime_pow hpp hpos, Nat.totient_prime_pow hpp (by omega),
    Nat.factorization_pow]
  simp

/-- For every nonzero `n : ℕ`, `numGeneralizedCurves (ZMod n)` equals both the product of the
prime-power counts `numGeneralizedCurves (ZMod (p ^ n.factorization p))` over `p ∈ n.primeFactors`
and `Nat.totient (n ^ 5)`. -/
theorem numGeneralizedCurves_zmod_eq_prod_and_totient_pow_five (n : ℕ) [NeZero n] :
    numGeneralizedCurves (ZMod n) =
        ∏ p ∈ n.primeFactors, numGeneralizedCurves (ZMod (p ^ n.factorization p)) ∧
      numGeneralizedCurves (ZMod n) = Nat.totient (n ^ 5) :=
  ⟨numGeneralizedCurves_zmod_eq_prod_primeFactors (NeZero.ne n),
    numGeneralizedCurves_zmod_eq_totient_pow_five n⟩

end GeneralizedCurvesCount

section GeneralizedOrbits

private lemma totient_pow_four (n : ℕ) : Nat.totient (n ^ 4) = Nat.totient n * n ^ 3 := by
  apply Nat.cast_injective (R := ℚ)
  simp only [Nat.totient_eq_mul_prod_factors, Nat.primeFactors_pow n (by decide : 4 ≠ 0),
    Nat.cast_mul, Nat.cast_pow]
  ring

/-- Orbit-size divisibility and formula for generalized Weierstrass elliptic curves over
`ZMod n` (`n ≠ 0`): `Nat.card W.autGroup ∣ Nat.totient (n ^ 4)` and
`numIsomGeneralizedCurves W = Nat.totient (n ^ 4) / Nat.card W.autGroup`. -/
theorem numIsomGeneralizedCurves_zmod_eq {n : ℕ} [NeZero n]
    (W : WeierstrassCurve (ZMod n)) [W.IsElliptic] :
    Nat.card W.autGroup ∣ Nat.totient (n ^ 4) ∧
      numIsomGeneralizedCurves W = Nat.totient (n ^ 4) / Nat.card W.autGroup := by
  have hcard : Nat.card (ZMod n)ˣ * Nat.card (ZMod n) ^ 3 = Nat.totient (n ^ 4) := by
    rw [natCard_units_zmod, Nat.card_eq_fintype_card, ZMod.card, totient_pow_four]
  simpa only [hcard] using numIsomGeneralizedCurves_eq W

end GeneralizedOrbits

section GeneralizedClassesCount

private lemma numGeneralizedCurves_eq_mul_numGeneralizedClasses {n k : ℕ} [NeZero n]
    (hk : ∀ W : WeierstrassCurve (ZMod n), W.IsElliptic → numIsomGeneralizedCurves W = k) :
    numGeneralizedCurves (ZMod n) = numGeneralizedClasses (ZMod n) * k := by
  classical
  have := finite_weierstrassCurve (R := ZMod n)
  let X := { W : WeierstrassCurve (ZMod n) // W.IsElliptic }
  let C := Quotient (generalizedSetoid (ZMod n))
  let _ : Fintype X := Fintype.ofFinite X
  let _ : Fintype C := Fintype.ofFinite C
  let q : X → C := Quotient.mk (generalizedSetoid (ZMod n))
  have hfib : ∀ c : C, { W : X // q W = c } ≃ { W' : WeierstrassCurve (ZMod n) //
      W'.IsElliptic ∧ ∃ Ch : VariableChange (ZMod n), Ch • c.out.1 = W' } := fun c =>
    ⟨fun W => ⟨W.1.1, W.1.2, (generalizedSetoid_iff c.out W.1).mp
        (Quotient.exact ((Quotient.out_eq c).trans W.2.symm))⟩,
     fun W' => ⟨⟨W'.1, W'.2.1⟩,
        (Quotient.sound ((generalizedSetoid_iff c.out ⟨W'.1, W'.2.1⟩).mpr W'.2.2)).symm.trans
          (Quotient.out_eq c)⟩,
     fun _ => rfl, fun _ => rfl⟩
  rw [numGeneralizedCurves_def, Nat.card_eq_fintype_card,
    ← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]
  have hfib_card : ∀ c : C, Fintype.card { W : X // q W = c } = k := fun c => by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (hfib c), ← numIsomGeneralizedCurves_def]
    exact hk c.out.1 c.out.2
  rw [Finset.sum_congr rfl fun c _ => hfib_card c, Finset.sum_const, smul_eq_mul,
    Finset.card_univ, ← Nat.card_eq_fintype_card, ← numGeneralizedClasses_def]

/-- When `Nat.Coprime n 6`, the generalized and reduced isomorphism class counts over `ZMod n`
coincide. -/
theorem numGeneralizedClasses_zmod_eq_numReducedClasses_of_coprime_six {n : ℕ}
    (hn : Nat.Coprime n 6) :
    numGeneralizedClasses (ZMod n) = numReducedClasses (ZMod n) :=
  numGeneralizedClasses_eq_numReducedClasses
    (isUnit_dvd_of_coprime 2 hn (by decide))
    (isUnit_dvd_of_coprime 3 hn (by decide))

/-- Exact number of generalized isomorphism classes over `ZMod (p ^ m)` when `Nat.Coprime p 6`
and `m ≥ 1`, classified by `p % 12`. -/
theorem numGeneralizedClasses_zmod_prime_pow_of_coprime_six {p m : ℕ} (hp : p.Prime)
    (hcop : Nat.Coprime p 6) (hm : 1 ≤ m) :
    numGeneralizedClasses (ZMod (p ^ m)) = 2 * p ^ m +
      (if p % 12 = 1 then 6 else if p % 12 = 5 then 2 else if p % 12 = 7 then 4 else 0) := by
  have hcop_pow : Nat.Coprime (p ^ m) 6 := hcop.pow_left m
  have h2 : IsUnit (2 : ZMod (p ^ m)) := isUnit_dvd_of_coprime 2 hcop_pow (by decide)
  have h3 : IsUnit (3 : ZMod (p ^ m)) := isUnit_dvd_of_coprime 3 hcop_pow (by decide)
  rw [numGeneralizedClasses_eq_numReducedClasses h2 h3]
  exact numReducedClasses_zmod_prime_pow hp (gt_three_of_prime_of_coprime_six hp hcop) hm

/-- Over `ZMod 2`, there are `5` isomorphism classes of generalized Weierstrass elliptic
curves. -/
theorem numGeneralizedClasses_zmod_two : numGeneralizedClasses (ZMod 2) = 5 :=
  numGeneralizedClasses_zmod_examples.1

/-- Over `ZMod (2 ^ m)` (`m ≥ 2`), there are `2 * 2 ^ m` isomorphism classes of generalized
Weierstrass elliptic curves. -/
theorem numGeneralizedClasses_zmod_two_pow {m : ℕ} (hm : 2 ≤ m) :
    numGeneralizedClasses (ZMod (2 ^ m)) = 2 * 2 ^ m := by
  have : NeZero (2 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hk : ∀ W : WeierstrassCurve (ZMod (2 ^ m)), W.IsElliptic →
      numIsomGeneralizedCurves W = 2 ^ (4 * m - 2) := fun W _ => by
    have horb := (numIsomGeneralizedCurves_zmod_eq W).2
    rw [natCard_autGroup_zmod_two_pow hm W, ← pow_mul, mul_comm m 4,
      Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 4 * m)] at horb
    rw [horb, show (2 : ℕ) ^ (4 * m - 1) = 2 ^ (4 * m - 2) * 2 by
      rw [← pow_succ]; congr 1; omega,
      Nat.mul_one, Nat.mul_div_cancel _ (by decide)]
  have hsum := numGeneralizedCurves_eq_mul_numGeneralizedClasses hk
  rw [numGeneralizedCurves_zmod_prime_pow Nat.prime_two (by omega),
    Nat.totient_prime_pow Nat.prime_two (by omega : 0 < 5 * m), Nat.mul_one] at hsum
  have hexp : 2 ^ (5 * m - 1) = (2 * 2 ^ m) * 2 ^ (4 * m - 2) := by
    rw [show (2 : ℕ) * 2 ^ m = 2 ^ (m + 1) by rw [← pow_succ'], ← pow_add]
    congr 1; omega
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hsum.symm.trans hexp)

/-- Over `ZMod 3`, there are `8` isomorphism classes of generalized Weierstrass elliptic
curves. -/
theorem numGeneralizedClasses_zmod_three : numGeneralizedClasses (ZMod 3) = 8 :=
  numGeneralizedClasses_zmod_examples.2.1

/-- Over `ZMod (3 ^ m)` (`m ≥ 2`), there are `2 * 3 ^ m` isomorphism classes of generalized
Weierstrass elliptic curves. -/
theorem numGeneralizedClasses_zmod_three_pow {m : ℕ} (hm : 2 ≤ m) :
    numGeneralizedClasses (ZMod (3 ^ m)) = 2 * 3 ^ m := by
  have : NeZero (3 ^ m) := ⟨pow_ne_zero m (by decide)⟩
  have hk : ∀ W : WeierstrassCurve (ZMod (3 ^ m)), W.IsElliptic →
      numIsomGeneralizedCurves W = 3 ^ (4 * m - 1) := fun W _ => by
    have horb := (numIsomGeneralizedCurves_zmod_eq W).2
    rw [natCard_autGroup_zmod_three_pow hm W, ← pow_mul, mul_comm m 4,
      Nat.totient_prime_pow Nat.prime_three (by omega : 0 < 4 * m)] at horb
    rw [horb, show 3 ^ (4 * m - 1) * (3 - 1) = 3 ^ (4 * m - 1) * 2 by rfl,
      Nat.mul_div_cancel _ (by decide)]
  have hsum := numGeneralizedCurves_eq_mul_numGeneralizedClasses hk
  rw [numGeneralizedCurves_zmod_prime_pow Nat.prime_three (by omega),
    Nat.totient_prime_pow Nat.prime_three (by omega : 0 < 5 * m)] at hsum
  have hexp : 3 ^ (5 * m - 1) * (3 - 1) = (2 * 3 ^ m) * 3 ^ (4 * m - 1) := by
    rw [show (3 - 1 : ℕ) = 2 by rfl, mul_comm _ 2, mul_assoc, ← pow_add]
    congr 2; omega
  exact Nat.eq_of_mul_eq_mul_right (by positivity) (hsum.symm.trans hexp)

/-- Unified closed formula for `numGeneralizedClasses (ZMod (p ^ m))` for every prime `p`
and `m ≥ 1`. -/
theorem numGeneralizedClasses_zmod_prime_pow {p m : ℕ} (hp : p.Prime) (hm : 1 ≤ m) :
    numGeneralizedClasses (ZMod (p ^ m)) =
      2 * p ^ m +
        (if p = 2 ∧ m = 1 then 1
         else if p = 3 ∧ m = 1 then 2
         else if p % 12 = 1 then 6
         else if p % 12 = 5 then 2
         else if p % 12 = 7 then 4
         else 0) := by
  by_cases hp2 : p = 2
  · subst hp2
    by_cases hm1 : m = 1
    · subst hm1; simpa using numGeneralizedClasses_zmod_two
    · simpa [hm1] using numGeneralizedClasses_zmod_two_pow (by omega)
  · by_cases hp3 : p = 3
    · subst hp3
      by_cases hm1 : m = 1
      · subst hm1; simpa using numGeneralizedClasses_zmod_three
      · simpa [hm1] using numGeneralizedClasses_zmod_three_pow (by omega)
    · have hcop : Nat.Coprime p 6 :=
        (show (6 : ℕ) = 2 * 3 by rfl) ▸
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2).mul_right
            ((Nat.coprime_primes hp Nat.prime_three).mpr hp3)
      simpa [hp2, hp3] using numGeneralizedClasses_zmod_prime_pow_of_coprime_six hp hcop hm

/-- For any nonzero squarefree `n : ℕ`, `numGeneralizedClasses (ZMod n)` equals the product
of `numGeneralizedClasses (ZMod p)` over `p ∈ n.primeFactors`. -/
theorem numGeneralizedClasses_zmod_eq_prod_primeFactors_of_squarefree {n : ℕ} (hn0 : n ≠ 0)
    (hsq : Squarefree n) :
    numGeneralizedClasses (ZMod n) = ∏ p ∈ n.primeFactors, numGeneralizedClasses (ZMod p) := by
  rw [numGeneralizedClasses_zmod_eq_prod_primeFactors hn0]
  exact Finset.prod_congr rfl fun p hp => by
    rw [factorization_eq_one_of_squarefree hn0 hsq hp, pow_one]

/-- Explicit Kronecker-symbol product formula for `numGeneralizedClasses (ZMod n)` for any
nonzero squarefree `n : ℕ`. -/
theorem numGeneralizedClasses_zmod_eq_prod_formula_of_squarefree {n : ℕ} (hn0 : n ≠ 0)
    (hsq : Squarefree n) :
    (numGeneralizedClasses (ZMod n) : ℤ) =
      ∏ p ∈ n.primeFactors, (2 * (p : ℤ) + 3 + TauCeti.kroneckerSym (-4) p +
        2 * TauCeti.kroneckerSym (-3) p) := by
  rw [numGeneralizedClasses_zmod_eq_prod_primeFactors_of_squarefree hn0 hsq, Nat.cast_prod]
  exact Finset.prod_congr rfl fun p hp =>
    numGeneralizedClasses_zmod_prime (Nat.prime_of_mem_primeFactors hp)

/-- For any finite set `S` of primes,
`numGeneralizedClasses (ZMod (∏ p ∈ S, p)) = ∏ p ∈ S, numGeneralizedClasses (ZMod p)`. -/
theorem numGeneralizedClasses_zmod_prod_primes (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    numGeneralizedClasses (ZMod (∏ p ∈ S, p)) = ∏ p ∈ S, numGeneralizedClasses (ZMod p) := by
  have : ∀ p : S, NeZero (p : ℕ) := fun p => ⟨(hS p.1 p.2).ne_zero⟩
  have h := numGeneralizedClasses_zmod_prod (fun p : S => (p : ℕ)) fun i j hij =>
    (Nat.coprime_primes (hS i.1 i.2) (hS j.1 j.2)).mpr fun h => hij (Subtype.ext h)
  rwa [Finset.prod_coe_sort S (fun p => p),
    Finset.prod_coe_sort S (fun p => numGeneralizedClasses (ZMod p))] at h

/-- Explicit product formula for `numGeneralizedClasses (ZMod n)` for an arbitrary nonzero
natural number `n : ℕ`. -/
theorem numGeneralizedClasses_zmod_eq_prod_formula {n : ℕ} (hn0 : n ≠ 0) :
    numGeneralizedClasses (ZMod n) =
      ∏ p ∈ n.primeFactors,
        (2 * p ^ n.factorization p +
          if p = 2 ∧ n.factorization p = 1 then 1
          else if p = 3 ∧ n.factorization p = 1 then 2
          else if p % 12 = 1 then 6
          else if p % 12 = 5 then 2
          else if p % 12 = 7 then 4
          else 0) := by
  rw [numGeneralizedClasses_zmod_eq_prod_primeFactors hn0]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hdvd := Nat.dvd_of_mem_primeFactors hp
  exact numGeneralizedClasses_zmod_prime_pow hpp (hpp.factorization_pos_of_dvd hn0 hdvd)

end GeneralizedClassesCount

end Papers.arxiv_2310_11768
