module

public import Papers.arxiv_2311_09666.SimplePresentation
public import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.GroupTheory.Subgroup.Center
import all Papers.arxiv_2311_09666.FrobeniusAffine
import all Papers.arxiv_2311_09666.SimplePresentation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gyurki, Sona Pavlikova, Jozef Siran,
   "Orientably-regular embeddings of complete multigraphs", arXiv:2311.09666,
   https://arxiv.org/abs/2311.09666, DOI: https://doi.org/10.1016/j.jctb.2024.11.004. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Lifted Multigraph Presentations, Quotient Structure, and Semidirect-Product Model

This module formalizes the lifted presentation `\eqref{eq:Gqt}`–`\eqref{eq:rel3t}` and
explicit semidirect-product model for Section 5 of Gyürki–Pavlíková–Širáň (`arXiv:2311.09666`):
- `coeffLiftSum`, `alphaEvenLift`, `multigraphRelators`, `IsAdmissibleMultigraphParams`:
  lifted relators, canonical integer coefficient lifts, and repaired admissibility conditions.
- `multigraph_zpowers_le_center`, `multigraphRelators_mulEquiv_of_modEq`,
  `multigraphQuotientSimpleEquiv`, `multigraph_quotient_agl`: universal central-extension quotient
  onto $\mathrm{AGL}(1, q)$ and congruence invariance modulo $t$.
- `multigraphAct`, `MultigraphModelGroup`, `card_multigraphModelGroup`,
  `multigraphPresentedMulEquivModel`: explicit semidirect-product model of order $q(q - 1)t$ and
  presentation isomorphism for admissible parameters.
-/

public section

namespace Papers.arxiv_2311_09666

open PaperLib Polynomial TauCeti
open scoped PaperLib.RibbonGraph

/-! ### Section 1: Relators, Coefficient Lifts, and Admissible Parameters -/

section RelatorsAndParams

/-- Sum of the canonical integer coefficient lifts of a monic degree-$k$ polynomial
$\mu = X^k + \sum_{i=0}^{k-1} a_i X^i \in \mathbb{F}_p[X]$ used in `fgW p k μ`. -/
def coeffLiftSum (k : ℕ) {p : ℕ} (μ : Polynomial (ZMod p)) : ℕ :=
  1 + ∑ i ∈ Finset.range k, (μ.coeff i).val

/-- Definitional unfolding of `coeffLiftSum`. -/
theorem coeffLiftSum_def (k : ℕ) {p : ℕ} (μ : Polynomial (ZMod p)) :
    coeffLiftSum k μ = 1 + ∑ i ∈ Finset.range k, (μ.coeff i).val := by rfl

/-- The paper's even integer lift $\alpha(\mu) \in \{1, \ldots, p - 1\} \cup
\{p + 1, \ldots, 2p - 1\}$ congruent modulo $p$ to `coeffLiftSum k μ` (for odd prime $p$). -/
def alphaEvenLift (p k : ℕ) (μ : Polynomial (ZMod p)) : ℕ :=
  let r := coeffLiftSum k μ % p
  if Even r then r else r + p

/-- Definitional unfolding of `alphaEvenLift`. -/
theorem alphaEvenLift_def (p k : ℕ) (μ : Polynomial (ZMod p)) :
    alphaEvenLift p k μ =
      if Even (coeffLiftSum k μ % p) then coeffLiftSum k μ % p
      else coeffLiftSum k μ % p + p := by rfl

/-- Defining relator set `\eqref{eq:Gqt}`–`\eqref{eq:rel3t}` for a $t$-fold lift of
`simpleRelators p k μ` with integer parameters `a`, `b`, `c`, and `e`. -/
@[expose] def multigraphRelators (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) : Set (FreeGroup (Fin 2)) :=
  { fgY ^ ((p ^ k - 1) * t), (fgX * fgY) ^ 2, rcomm fgX (fgY ^ (p ^ k - 1)),
    fgX ^ expectedFaceLen (p ^ k) * fgY ^ ((1 - (p ^ k : ℤ)) * a),
    (fgX * fgY * fgYq (p ^ k)) ^ p * fgY ^ ((1 - (p ^ k : ℤ)) * b),
    fgW p k μ * fgY ^ ((1 - (p ^ k : ℤ)) * c) } ∪
  { r | ∃ i : ℕ, 1 ≤ i ∧ i ≤ k - 1 ∧
      r = rcomm (fgX * fgY * fgYq (p ^ k))
            (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) *
          fgY ^ ((1 - (p ^ k : ℤ)) * e i) }

/-- Repaired admissibility predicate for Theorem 3: Part (I) for odd $q = p^k$
(with repaired congruence $2c \equiv S(\mu) \pmod t$, equivalently $c \equiv S(\mu)(t + 1)/2
\pmod t$) and Part (II) for even $q = p^k$. -/
def IsAdmissibleMultigraphParams (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) : Prop :=
  1 ≤ t ∧ (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e i : ZMod t) = 0) ∧
  if Even (p ^ k) then
    (b : ZMod t) = 0 ∧
    (((a : ZMod t) = -1 ∧ (c : ZMod t) = 0) ∨
      (Even t ∧ (a : ZMod t) = ((t / 2 : ℕ) : ZMod t) - 1 ∧
        (c : ZMod t) = ((t / 2 : ℕ) : ZMod t)))
  else
    Odd t ∧
    (a : ZMod t) = (if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ZMod t) else -1) ∧
    (b : ZMod t) = (((p + t) / 2 : ℕ) : ZMod t) ∧
    (c : ZMod t) = (coeffLiftSum k μ : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t)

/-- Unfolding `IsAdmissibleMultigraphParams`. -/
theorem isAdmissibleMultigraphParams_iff (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    IsAdmissibleMultigraphParams p k t μ a b c e ↔
      1 ≤ t ∧ (∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e i : ZMod t) = 0) ∧
      if Even (p ^ k) then
        (b : ZMod t) = 0 ∧
        (((a : ZMod t) = -1 ∧ (c : ZMod t) = 0) ∨
          (Even t ∧ (a : ZMod t) = ((t / 2 : ℕ) : ZMod t) - 1 ∧
            (c : ZMod t) = ((t / 2 : ℕ) : ZMod t)))
      else
        Odd t ∧
        (a : ZMod t) = (if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ZMod t) else -1) ∧
        (b : ZMod t) = (((p + t) / 2 : ℕ) : ZMod t) ∧
        (c : ZMod t) = (coeffLiftSum k μ : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t) := by rfl

/-- Any admissible parameter tuple has `1 ≤ t`. -/
theorem IsAdmissibleMultigraphParams.one_le {p k t : ℕ} {μ : Polynomial (ZMod p)}
    {a b c : ℤ} {e : ℕ → ℤ} (h : IsAdmissibleMultigraphParams p k t μ a b c e) : 1 ≤ t :=
  ((isAdmissibleMultigraphParams_iff p k t μ a b c e).mp h).1

/-- For odd `t`, `(c : ZMod t) = S * ((t + 1) / 2)` is equivalent to `2 * (c : ZMod t) = S`. -/
theorem zmod_two_mul_eq_iff_eq_mul_half_succ {t : ℕ} (ht : Odd t) (c : ℤ) (S : ℕ) :
    (c : ZMod t) = (S : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t) ↔
      2 * (c : ZMod t) = (S : ZMod t) := by
  obtain ⟨m, rfl⟩ := ht
  have h2m1 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
  have h2h : (2 : ZMod (2 * m + 1)) * (((2 * m + 1 + 1) / 2 : ℕ) : ZMod (2 * m + 1)) = 1 := by
    rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega]; push_cast at h2m1 ⊢; linear_combination h2m1
  exact ⟨fun hc ↦ by rw [hc, ← mul_assoc, mul_comm (2 : ZMod (2 * m + 1)), mul_assoc, h2h, mul_one],
    fun h2c ↦ by
      rw [← mul_one (c : ZMod (2 * m + 1)), ← h2h, ← mul_assoc, mul_comm (c : ZMod (2 * m + 1)),
        h2c]⟩

private lemma one_le_k_of_four_lt {p k : ℕ} (hq : 4 < p ^ k) : 1 ≤ k := by
  by_contra h; have hk0 : k = 0 := by omega
  rw [hk0, pow_zero] at hq; omega

private lemma prime_eq_two_of_even_pow {p k : ℕ} [Fact p.Prime] (hev : Even (p ^ k)) : p = 2 :=
  ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp
    (Nat.Prime.dvd_of_dvd_pow Nat.prime_two (even_iff_two_dvd.mp hev))).symm

private lemma odd_prime_of_not_even_pow {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (hodd : ¬ Even (p ^ k)) : Odd p := by
  by_contra h
  have hp2 : p = 2 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_two Fact.out).mp
    (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h))).symm
  exact hodd (by rw [hp2]; exact even_iff_two_dvd.mpr (dvd_pow_self 2 (by omega)))

private lemma odd_coeffLiftSum_of_even_primePow {p k : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    (heven : Even (p ^ k)) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    Odd (coeffLiftSum k μ) := by
  have hp2 : p = 2 := prime_eq_two_of_even_pow heven; subst hp2
  have hcast : (coeffLiftSum k μ : ZMod 2) ≠ 0 := by
    have hev1 := isMonicPrimitivePoly_eval_one_ne_zero hμ (by omega)
    rw [Polynomial.eval_eq_sum_range, hμ.2.1, Finset.sum_range_succ,
      show μ.coeff k = 1 by rw [← hμ.2.1]; exact hμ.1.coeff_natDegree] at hev1
    rw [coeffLiftSum_def]; push_cast; simpa [add_comm] using hev1
  rw [Nat.odd_iff]
  have hndvd : ¬ 2 ∣ coeffLiftSum k μ := fun hd ↦ hcast ((ZMod.natCast_eq_zero_iff _ 2).mpr hd)
  omega

end RelatorsAndParams

/-! ### Section 2: Presentation Relations, Congruence Invariance, and `AGL(1, q)` Quotient -/

section PresentationQuotient

private lemma mk_fgX {R : Set (FreeGroup (Fin 2))} :
    PresentedGroup.mk R fgX = PresentedGroup.of 0 := rfl

private lemma mk_fgY {R : Set (FreeGroup (Fin 2))} :
    PresentedGroup.mk R fgY = PresentedGroup.of 1 := rfl

private lemma mk_fgYq (R : Set (FreeGroup (Fin 2))) (q : ℕ) :
    PresentedGroup.mk R (fgYq q) =
      if Even q then 1 else (PresentedGroup.of 1 : PresentedGroup R) ^ ((q - 1) / 2) := by
  change PresentedGroup.mk R (if Even q then 1 else fgY ^ ((q - 1) / 2)) = _
  split_ifs <;> simp [mk_fgY]

private lemma multigraph_rel_y_pow (p k t : ℕ) (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    (PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
      ((p ^ k - 1) * t) = 1 := by
  simpa [map_pow, mk_fgY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e) (Or.inl (Or.inl rfl))

private lemma multigraph_rel_xy_sq (p k t : ℕ) (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    ((PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) *
      PresentedGroup.of 1) ^ 2 = 1 := by
  simpa [map_pow, map_mul, mk_fgX, mk_fgY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inl rfl)))

private lemma multigraph_rel_comm_yq1 (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    Commute (PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e))
      (PresentedGroup.of 1 ^ (p ^ k - 1)) := by
  simpa [map_rcomm, map_pow, mk_fgX, mk_fgY, rcomm_eq_one_iff_commute] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inr (Or.inl rfl))))

private lemma multigraph_rel_x_pow (p k t : ℕ) (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    (PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
      expectedFaceLen (p ^ k) * PresentedGroup.of 1 ^ ((1 - (p ^ k : ℤ)) * a) = 1 := by
  simpa [map_mul, map_pow, map_zpow, mk_fgX, mk_fgY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))

private lemma multigraph_rel_trans_pow (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    ((PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) *
      PresentedGroup.of 1 *
      (if Even (p ^ k) then 1 else PresentedGroup.of 1 ^ ((p ^ k - 1) / 2))) ^ p *
      PresentedGroup.of 1 ^ ((1 - (p ^ k : ℤ)) * b) = 1 := by
  simpa [map_mul, map_pow, map_zpow, mk_fgX, mk_fgY, mk_fgYq] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))

private lemma multigraph_rel_W (p k t : ℕ) (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    PresentedGroup.mk (multigraphRelators p k t μ a b c e) (fgW p k μ) *
      (PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        ((1 - (p ^ k : ℤ)) * c) = 1 := by
  simpa [map_mul, map_zpow, mk_fgY] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private lemma multigraph_rel_comm_trans (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) {i : ℕ} (hi1 : 1 ≤ i) (hik : i ≤ k - 1) :
    let G := PresentedGroup (multigraphRelators p k t μ a b c e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
    let yq : G := if Even (p ^ k) then 1 else y ^ ((p ^ k - 1) / 2)
    rcomm (x * y * yq) (y ^ i * (x * y * yq) * (y ^ i)⁻¹) *
      y ^ ((1 - (p ^ k : ℤ)) * e i) = 1 := by
  simpa [map_mul, map_rcomm, map_pow, map_inv, map_zpow, mk_fgX, mk_fgY, mk_fgYq] using
    PresentedGroup.one_of_mem (rels := multigraphRelators p k t μ a b c e)
      (Or.inr ⟨i, hi1, hik, rfl⟩)

private lemma multigraph_closure_y_z_eq_top (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    Subgroup.closure
      ({(PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)),
        PresentedGroup.of 0 * PresentedGroup.of 1} : Set _) = ⊤ := by
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  rw [eq_top_iff, ← PresentedGroup.closure_range_of (multigraphRelators p k t μ a b c e),
    Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩; fin_cases i
  · change (PresentedGroup.of 0 : G) ∈ _
    rw [show (PresentedGroup.of 0 : G) =
        (PresentedGroup.of 0 * PresentedGroup.of 1) * (PresentedGroup.of 1)⁻¹ by group]
    exact mul_mem (Subgroup.subset_closure (by simp)) (inv_mem (Subgroup.subset_closure (by simp)))
  · change (PresentedGroup.of 1 : G) ∈ _; exact Subgroup.subset_closure (by simp)

/-- The cyclic subgroup $N = \langle y^{q-1} \rangle$ is central in the presented group
`PresentedGroup (multigraphRelators p k t μ a b c e)`. -/
theorem multigraph_zpowers_le_center (p k t : ℕ) (μ : Polynomial (ZMod p))
    (a b c : ℤ) (e : ℕ → ℤ) :
    Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1)) ≤ Subgroup.center _ := by
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  set yq1 : G := PresentedGroup.of 1 ^ (p ^ k - 1)
  refine Subgroup.zpowers_le.mpr (Subgroup.mem_center_iff.mpr fun g ↦ ?_)
  have hle : (⊤ : Subgroup G) ≤ Subgroup.centralizer {yq1} := by
    rw [← PresentedGroup.closure_range_of (multigraphRelators p k t μ a b c e),
      Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩; fin_cases i
    · change (PresentedGroup.of 0 : G) ∈ _
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (multigraph_rel_comm_yq1 p k t μ a b c e).eq
    · change (PresentedGroup.of 1 : G) ∈ _
      exact Subgroup.mem_centralizer_singleton_iff.mpr
        (Commute.pow_right (Commute.refl (PresentedGroup.of 1 : G)) (p ^ k - 1)).eq
  exact Subgroup.mem_centralizer_singleton_iff.mp (hle (Subgroup.mem_top g))

private lemma zpow_one_sub_mul_eq_of_modEq {G : Type*} [Group G] {y : G} {q t : ℕ} (hq : 1 ≤ q)
    (hyt : y ^ ((q - 1) * t) = 1) {u v : ℤ} (huv : (u : ZMod t) = v) :
    y ^ ((1 - (q : ℤ)) * u) = y ^ ((1 - (q : ℤ)) * v) := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v u t).mp huv.symm
  have h1q : (1 - (q : ℤ)) * u = (1 - (q : ℤ)) * v + -((((q - 1) * t : ℕ) : ℤ) * m) := by
    have : u = v + (t : ℤ) * m := by linarith
    rw [this]; zify [hq]; ring
  rw [h1q, zpow_add, zpow_neg, zpow_mul y (((q - 1) * t : ℕ) : ℤ) m, zpow_natCast, hyt,
    one_zpow, inv_one, mul_one]

private def multigraphModHom {p k t : ℕ} [Fact p.Prime] (μ : Polynomial (ZMod p))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {e₁ e₂ : ℕ → ℤ}
    (ha : (a₁ : ZMod t) = a₂) (hb : (b₁ : ZMod t) = b₂) (hc : (c₁ : ZMod t) = c₂)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e₁ i : ZMod t) = e₂ i) :
    PresentedGroup (multigraphRelators p k t μ a₁ b₁ c₁ e₁) →*
      PresentedGroup (multigraphRelators p k t μ a₂ b₂ c₂ e₂) :=
  let R₂ := multigraphRelators p k t μ a₂ b₂ c₂ e₂
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ (PresentedGroup.of i : PresentedGroup R₂)) <| by
    have hq1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    have hlift : FreeGroup.lift (fun i : Fin 2 ↦ (PresentedGroup.of i : PresentedGroup R₂)) =
        PresentedGroup.mk R₂ := by ext i; rfl
    rw [hlift]
    have hyt := multigraph_rel_y_pow p k t μ a₂ b₂ c₂ e₂
    have hshift : ∀ (u : FreeGroup (Fin 2)) (w₁ w₂ : ℤ), (w₁ : ZMod t) = w₂ →
        u * fgY ^ ((1 - (p ^ k : ℤ)) * w₂) ∈ R₂ →
        PresentedGroup.mk R₂ (u * fgY ^ ((1 - (p ^ k : ℤ)) * w₁)) = 1 := fun u w₁ w₂ hw hmem ↦ by
      rw [map_mul, map_zpow, mk_fgY,
        show (1 - (p : ℤ) ^ k) * w₁ = (1 - ((p ^ k : ℕ) : ℤ)) * w₁ by push_cast; rfl,
        zpow_one_sub_mul_eq_of_modEq (q := p ^ k) hq1 hyt hw, ← mk_fgY, ← map_zpow, ← map_mul]
      simpa using PresentedGroup.one_of_mem hmem
    rintro r ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi1, hik, rfl⟩)
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inl rfl))
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inr (Or.inl rfl)))
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact hshift _ _ _ ha (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hshift _ _ _ hb (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
    · exact hshift _ _ _ hc (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
    · exact hshift _ _ _ (he i hi1 hik) (Or.inr ⟨i, hi1, hik, rfl⟩)

/-- Replacing `(a, b, c, e)` by parameters congruent modulo `t` yields canonically isomorphic
presented groups preserving both generators `of 0` and `of 1`. -/
def multigraphRelators_mulEquiv_of_modEq {p k t : ℕ} [Fact p.Prime] (μ : Polynomial (ZMod p))
    {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {e₁ e₂ : ℕ → ℤ}
    (ha : (a₁ : ZMod t) = a₂) (hb : (b₁ : ZMod t) = b₂) (hc : (c₁ : ZMod t) = c₂)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e₁ i : ZMod t) = e₂ i) :
    PresentedGroup (multigraphRelators p k t μ a₁ b₁ c₁ e₁) ≃*
      PresentedGroup (multigraphRelators p k t μ a₂ b₂ c₂ e₂) where
  toFun := multigraphModHom μ ha hb hc he
  invFun := multigraphModHom μ ha.symm hb.symm hc.symm (fun i h1 h2 ↦ (he i h1 h2).symm)
  left_inv g := DFunLike.congr_fun (PresentedGroup.ext
    (φ := (multigraphModHom μ ha.symm hb.symm hc.symm (fun i h1 h2 ↦ (he i h1 h2).symm)).comp
      (multigraphModHom μ ha hb hc he))
    (ψ := MonoidHom.id _) fun i ↦ by simp [multigraphModHom]) g
  right_inv g := DFunLike.congr_fun (PresentedGroup.ext
    (φ := (multigraphModHom μ ha hb hc he).comp
      (multigraphModHom μ ha.symm hb.symm hc.symm (fun i h1 h2 ↦ (he i h1 h2).symm)))
    (ψ := MonoidHom.id _) fun i ↦ by simp [multigraphModHom]) g
  map_mul' := map_mul (multigraphModHom μ ha hb hc he)

@[simp]
theorem multigraphRelators_mulEquiv_of_modEq_of {p k t : ℕ} [Fact p.Prime]
    (μ : Polynomial (ZMod p)) {a₁ b₁ c₁ a₂ b₂ c₂ : ℤ} {e₁ e₂ : ℕ → ℤ}
    (ha : (a₁ : ZMod t) = a₂) (hb : (b₁ : ZMod t) = b₂) (hc : (c₁ : ZMod t) = c₂)
    (he : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e₁ i : ZMod t) = e₂ i) (i : Fin 2) :
    multigraphRelators_mulEquiv_of_modEq (p := p) (k := k) μ ha hb hc he (PresentedGroup.of i) =
      PresentedGroup.of i := by
  change multigraphModHom μ ha hb hc he (PresentedGroup.of i) = PresentedGroup.of i
  simp [multigraphModHom]

private def multigraphToSimpleHom {p k : ℕ} [Fact p.Prime] (t : ℕ)
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    PresentedGroup (multigraphRelators p k t μ a b c e) →* PresentedGroup (simpleRelators p k μ) :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ PresentedGroup.of i) <| by
    have hq1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
    have hlift : FreeGroup.lift (fun i : Fin 2 ↦
        (PresentedGroup.of i : PresentedGroup (simpleRelators p k μ))) =
        PresentedGroup.mk (simpleRelators p k μ) := by ext i; rfl
    rw [hlift]
    have hvq1 : (PresentedGroup.of 1 : PresentedGroup (simpleRelators p k μ)) ^ (p ^ k - 1) = 1 :=
      by simpa [map_pow, mk_fgY] using
        PresentedGroup.one_of_mem (rels := simpleRelators p k μ) (Or.inl (Or.inl rfl))
    have hkill : ∀ (u : FreeGroup (Fin 2)) (w : ℤ), u ∈ simpleRelators p k μ →
        PresentedGroup.mk (simpleRelators p k μ) (u * fgY ^ ((1 - (p ^ k : ℤ)) * w)) = 1 := by
      intro u w hu
      rw [map_mul, map_zpow, mk_fgY, PresentedGroup.one_of_mem hu, one_mul,
        show (1 - (p : ℤ) ^ k) * w = ((p ^ k - 1 : ℕ) : ℤ) * (-w) by
          rw [Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one]; ring,
        zpow_mul, zpow_natCast, hvq1, one_zpow]
    rintro r ((rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi1, hik, rfl⟩)
    · rw [map_pow, mk_fgY, pow_mul, hvq1, one_pow]
    · exact PresentedGroup.one_of_mem (Or.inl (Or.inr (Or.inl rfl)))
    · simp only [map_rcomm, map_pow, mk_fgY, hvq1, rcomm_one_right]
    · exact hkill _ _ (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    · exact hkill _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · exact hkill _ _ (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    · exact hkill _ _ (Or.inr ⟨i, hi1, hik, rfl⟩)

private lemma simpleToMultigraphQuotHom_proof {p k : ℕ} [Fact p.Prime] (t : ℕ)
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] :
    ∀ r ∈ simpleRelators p k μ,
      FreeGroup.lift (fun i : Fin 2 ↦
        (QuotientGroup.mk' (Subgroup.zpowers
          ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
            (p ^ k - 1)))) (PresentedGroup.of i)) r = 1 := by
  let G := PresentedGroup (multigraphRelators p k t μ a b c e)
  let N := Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))
  let qN : G →* G ⧸ N := QuotientGroup.mk' N
  have hq1 : 1 ≤ p ^ k := Nat.one_le_pow k p (Fact.out : p.Prime).pos
  have hlift : FreeGroup.lift (fun i : Fin 2 ↦ qN (PresentedGroup.of i)) =
      qN.comp (PresentedGroup.mk (multigraphRelators p k t μ a b c e)) := by ext i; rfl
  rw [hlift]
  have hqNy : qN (PresentedGroup.of 1) ^ (p ^ k - 1) = 1 := by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_zpowers _)
  have hkill : ∀ (u : FreeGroup (Fin 2)) (w : ℤ),
      u * fgY ^ ((1 - (p ^ k : ℤ)) * w) ∈ multigraphRelators p k t μ a b c e →
      (qN.comp (PresentedGroup.mk (multigraphRelators p k t μ a b c e))) u = 1 := by
    intro u w hu
    have h := congrArg qN (PresentedGroup.one_of_mem hu)
    rw [map_mul, map_mul, map_zpow, map_zpow, mk_fgY,
      show (1 - (p : ℤ) ^ k) * w = ((p ^ k - 1 : ℕ) : ℤ) * (-w) by
        rw [Nat.cast_sub hq1, Nat.cast_pow, Nat.cast_one]; ring,
      zpow_mul, zpow_natCast, hqNy, one_zpow, mul_one, map_one] at h
    exact h
  rintro r ((rfl | rfl | rfl | rfl | rfl) | ⟨i, hi1, hik, rfl⟩)
  · rw [MonoidHom.comp_apply, map_pow, mk_fgY, map_pow]; exact hqNy
  · rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Or.inl (Or.inr (Or.inl rfl))), map_one]
  · exact hkill _ a (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  · exact hkill _ b (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  · exact hkill _ c (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))
  · exact hkill _ (e i) (Or.inr ⟨i, hi1, hik, rfl⟩)

private def simpleToMultigraphQuotHom {p k : ℕ} [Fact p.Prime] (t : ℕ)
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] :
    PresentedGroup (simpleRelators p k μ) →*
      (PresentedGroup (multigraphRelators p k t μ a b c e) ⧸
        Subgroup.zpowers
          ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
            (p ^ k - 1))) :=
  PresentedGroup.toGroup (simpleToMultigraphQuotHom_proof t μ a b c e)

private lemma multigraphToSimpleHom_of {p k : ℕ} [Fact p.Prime] (t : ℕ)
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) (i : Fin 2) :
    multigraphToSimpleHom (p := p) (k := k) t μ a b c e (PresentedGroup.of i) =
      PresentedGroup.of i :=
  PresentedGroup.toGroup.of _

private lemma simpleToMultigraphQuotHom_of {p k : ℕ} [Fact p.Prime] (t : ℕ)
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] (i : Fin 2) :
    simpleToMultigraphQuotHom (p := p) (k := k) t μ a b c e (PresentedGroup.of i) =
      QuotientGroup.mk (PresentedGroup.of i) :=
  PresentedGroup.toGroup.of (simpleToMultigraphQuotHom_proof t μ a b c e)

private lemma multigraphToSimpleHom_ker {p k t : ℕ} [Fact p.Prime]
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1)) ≤
      (multigraphToSimpleHom (p := p) (k := k) t μ a b c e).ker := by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker, map_pow, multigraphToSimpleHom_of]
  simpa [map_pow, mk_fgY] using
    PresentedGroup.one_of_mem (rels := simpleRelators p k μ) (Or.inl (Or.inl rfl))

/-- Explicit quotient isomorphism `(PresentedGroup (multigraphRelators ...)) ⧸ N ≃*
PresentedGroup (simpleRelators p k μ)` where `N = ⟨y^{q-1}⟩` is central. -/
noncomputable def multigraphQuotientSimpleEquiv {p k t : ℕ} [Fact p.Prime]
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] :
    (PresentedGroup (multigraphRelators p k t μ a b c e) ⧸
      Subgroup.zpowers
        ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
          (p ^ k - 1))) ≃*
      PresentedGroup (simpleRelators p k μ) :=
  let G := PresentedGroup (multigraphRelators p k t μ a b c e)
  let N := Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))
  let φ : G ⧸ N →* PresentedGroup (simpleRelators p k μ) :=
    QuotientGroup.lift N (multigraphToSimpleHom t μ a b c e)
      (multigraphToSimpleHom_ker μ a b c e)
  let ψ : PresentedGroup (simpleRelators p k μ) →* G ⧸ N :=
    simpleToMultigraphQuotHom t μ a b c e
  { toFun := φ
    invFun := ψ
    left_inv := fun g ↦ DFunLike.congr_fun
      (QuotientGroup.monoidHom_ext N (f := ψ.comp φ) (g := MonoidHom.id _)
        (PresentedGroup.ext (φ := (ψ.comp φ).comp (QuotientGroup.mk' N))
          (ψ := (MonoidHom.id _).comp (QuotientGroup.mk' N)) fun i ↦ by
            simp only [MonoidHom.comp_apply, MonoidHom.id_apply, QuotientGroup.mk'_apply]
            change ψ (QuotientGroup.lift N (multigraphToSimpleHom t μ a b c e)
              (multigraphToSimpleHom_ker μ a b c e) (QuotientGroup.mk (PresentedGroup.of i))) =
              QuotientGroup.mk (PresentedGroup.of i)
            rw [QuotientGroup.lift_mk, multigraphToSimpleHom_of]
            exact simpleToMultigraphQuotHom_of t μ a b c e i)) g
    right_inv := fun g ↦ DFunLike.congr_fun
      (PresentedGroup.ext (φ := φ.comp ψ) (ψ := MonoidHom.id _) fun i ↦ by
        simp only [MonoidHom.comp_apply, MonoidHom.id_apply]
        change φ (simpleToMultigraphQuotHom t μ a b c e (PresentedGroup.of i)) =
          PresentedGroup.of i
        rw [simpleToMultigraphQuotHom_of]
        change QuotientGroup.lift N (multigraphToSimpleHom t μ a b c e)
          (multigraphToSimpleHom_ker μ a b c e) (QuotientGroup.mk (PresentedGroup.of i)) = _
        rw [QuotientGroup.lift_mk, multigraphToSimpleHom_of]) g
    map_mul' := map_mul φ }

/-- `multigraphQuotientSimpleEquiv` maps `QuotientGroup.mk (PresentedGroup.of i)` to `of i`. -/
@[simp]
theorem multigraphQuotientSimpleEquiv_mk_of {p k t : ℕ} [Fact p.Prime]
    (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] (i : Fin 2) :
    multigraphQuotientSimpleEquiv (p := p) (k := k) (t := t) μ a b c e
      (QuotientGroup.mk (PresentedGroup.of i)) = PresentedGroup.of i := by
  change QuotientGroup.lift _ (multigraphToSimpleHom t μ a b c e)
    (multigraphToSimpleHom_ker μ a b c e) (QuotientGroup.mk (PresentedGroup.of i)) = _
  rw [QuotientGroup.lift_mk, multigraphToSimpleHom_of]

/-- For every prime power $q = p^k$ ($k \ge 1$), $t \ge 1$, monic primitive $\mu$, and arbitrary
parameters $(a, b, c, e)$: $N = \langle y^{q-1} \rangle$ is central in
$G = \mathrm{PresentedGroup}(\mathrm{multigraphRelators})$, $G / N \cong \mathrm{AGL}(1, q)$,
$G$ is finite with $|G| \le q(q - 1)t$, and $|G| = q(q - 1)t \iff \mathrm{ord}(y) = (q - 1)t$. -/
theorem multigraph_quotient_agl {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) (a b c : ℤ) (e : ℕ → ℤ)
    [(Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) ^
        (p ^ k - 1))).Normal] :
    let G := PresentedGroup (multigraphRelators p k t μ a b c e)
    let y : G := PresentedGroup.of 1
    let N := Subgroup.zpowers (y ^ (p ^ k - 1))
    N ≤ Subgroup.center G ∧
    Nonempty ((G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k)) ∧
    Finite G ∧
    Nat.card G ≤ p ^ k * (p ^ k - 1) * t ∧
    (Nat.card G = p ^ k * (p ^ k - 1) * t ↔ orderOf y = (p ^ k - 1) * t) := by
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  set y : G := PresentedGroup.of 1; set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  have hcenter : N ≤ Subgroup.center G := multigraph_zpowers_le_center p k t μ a b c e
  obtain ⟨eAff⟩ := theorem_pres hk hμ
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv μ a b c e).trans eAff
  have hq2 : 2 ≤ p ^ k := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)
  have hN_pow : (y ^ (p ^ k - 1)) ^ t = 1 := by
    rw [← pow_mul]; exact multigraph_rel_y_pow p k t μ a b c e
  have hfin_N : Finite N :=
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨t, by omega, hN_pow⟩).finite_zpowers
  have hfin_Q : Finite (G ⧸ N) := Finite.of_equiv _ eQ.symm.toEquiv
  have hfin_G : Finite G :=
    Finite.of_equiv ((G ⧸ N) × N) (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
  have hcard_Q : Nat.card (G ⧸ N) = p ^ k * (p ^ k - 1) := by
    rw [Nat.card_congr eQ.toEquiv, TauCeti.card_affineGroup, GaloisField.card p k (by omega)]
  have hcard_G : Nat.card G = p ^ k * (p ^ k - 1) * Nat.card N := by
    have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rwa [hcard_Q] at h
  have hord_N_le : Nat.card N ≤ t := by
    rw [Nat.card_zpowers]; exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one hN_pow)
  have hord_qy : orderOf (QuotientGroup.mk y : G ⧸ N) = p ^ k - 1 := by
    obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
    let eQ' : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e).trans (simplePresEquivAffine hk hξ)
    rw [← eQ'.orderOf_eq]
    change orderOf (simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e
        (QuotientGroup.mk (PresentedGroup.of 1)))) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one, orderOf_affineV hξ]
  have hiff : Nat.card G = p ^ k * (p ^ k - 1) * t ↔ orderOf y = (p ^ k - 1) * t := by
    have hpos : 0 < p ^ k * (p ^ k - 1) := Nat.mul_pos (by omega) (by omega)
    constructor
    · intro hEq
      have hcardN : orderOf (y ^ (p ^ k - 1)) = t := by
        rw [← Nat.card_zpowers]; exact Nat.eq_of_mul_eq_mul_left hpos (hcard_G.symm.trans hEq)
      obtain ⟨s, hs⟩ : p ^ k - 1 ∣ orderOf y := by
        rw [← hord_qy]
        exact orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one]; rfl)
      have hord_pow : orderOf (y ^ (p ^ k - 1)) = s := by
        rw [orderOf_pow' y (by omega), hs, Nat.gcd_eq_right (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hs, ← hord_pow, hcardN]
    · intro hy_ord
      have hord_pow : orderOf (y ^ (p ^ k - 1)) = t := by
        rw [orderOf_pow' y (by omega), hy_ord, Nat.gcd_eq_right (dvd_mul_right _ _),
          Nat.mul_div_cancel_left _ (by omega)]
      rw [hcard_G, Nat.card_zpowers, hord_pow]
  exact ⟨hcenter, ⟨eQ⟩, hfin_G, hcard_G ▸ Nat.mul_le_mul_left _ hord_N_le, hiff⟩

end PresentationQuotient

/-! ### Section 3: Explicit Semidirect-Product Model and Converse Isomorphism -/

section ExplicitModel

private lemma pow_mod_eq_one_mg {G : Type*} [Monoid G] {g : G} {m : ℕ} (hm : g ^ m = 1) (n : ℕ) :
    g ^ (n % m) = g ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n m]
  rw [pow_add, pow_mul, hm, one_pow, one_mul]

private noncomputable def fieldScaleAut {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) :
    MulAut (Multiplicative (GaloisField p k)) where
  toFun x := Multiplicative.ofAdd ((ξ : GaloisField p k) * x.toAdd)
  invFun x := Multiplicative.ofAdd (((ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) * x.toAdd)
  left_inv x := Multiplicative.toAdd.injective (by simp)
  right_inv x := Multiplicative.toAdd.injective (by simp)
  map_mul' x y := Multiplicative.toAdd.injective (by simp [mul_add])

private lemma fieldScaleAut_pow_toAdd {p k : ℕ} [Fact p.Prime] (ξ : (GaloisField p k)ˣ) (n : ℕ)
    (x : Multiplicative (GaloisField p k)) :
    ((fieldScaleAut ξ ^ n) x).toAdd = (ξ : GaloisField p k) ^ n * x.toAdd := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', MulAut.mul_apply]
    change (ξ : GaloisField p k) * ((fieldScaleAut ξ ^ n) x).toAdd = _
    rw [ih, ← mul_assoc, pow_succ']

/-- Action of `Multiplicative (ZMod ((p ^ k - 1) * t))` on `Multiplicative (GaloisField p k)`
sending the generator `1` to multiplication by the primitive unit `ξ`. -/
noncomputable def multigraphAct (p k t : ℕ) [Fact p.Prime] (ht : 1 ≤ t)
    (ξ : (GaloisField p k)ˣ) (hξ : orderOf ξ = p ^ k - 1) :
    Multiplicative (ZMod ((p ^ k - 1) * t)) →* MulAut (Multiplicative (GaloisField p k)) :=
  have _ : NeZero ((p ^ k - 1) * t) := ⟨(Nat.mul_pos (hξ ▸ orderOf_pos ξ) (by omega)).ne'⟩
  have hpow : fieldScaleAut ξ ^ ((p ^ k - 1) * t) = 1 := by
    ext x; have h1 := fieldScaleAut_pow_toAdd ξ ((p ^ k - 1) * t) x
    have hξp : (ξ : GaloisField p k) ^ ((p ^ k - 1) * t) = 1 := by
      rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hξ, pow_orderOf_eq_one, Units.val_one, one_pow]
    rw [hξp, one_mul] at h1; exact h1
  { toFun := fun z ↦ fieldScaleAut ξ ^ z.toAdd.val
    map_one' := by simp
    map_mul' := fun z₁ z₂ ↦ by
      change fieldScaleAut ξ ^ (z₁.toAdd + z₂.toAdd).val = _
      rw [ZMod.val_add, pow_mod_eq_one_mg hpow, pow_add] }

/-- Explicit semidirect-product model $\mathbb{F}_{p^k}^+ \rtimes C_{(p^k - 1)t}$ of order
$p^k (p^k - 1) t$ for the automorphism group of an orientably-regular $K_{p^k}^{(t)}$-map. -/
abbrev MultigraphModelGroup (p k t : ℕ) [Fact p.Prime] (ht : 1 ≤ t)
    (ξ : (GaloisField p k)ˣ) (hξ : orderOf ξ = p ^ k - 1) :=
  Multiplicative (GaloisField p k) ⋊[multigraphAct p k t ht ξ hξ]
    Multiplicative (ZMod ((p ^ k - 1) * t))

private abbrev cShift (q t : ℕ) (u : ℤ) : ZMod ((q - 1) * t) :=
  ((((q - 1 : ℕ) : ℤ) * u : ℤ) : ZMod ((q - 1) * t))

private lemma multigraphAct_ofAdd_nat_toAdd {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (n : ℕ)
    (x : Multiplicative (GaloisField p k)) :
    (multigraphAct p k t ht ξ hξ (Multiplicative.ofAdd (n : ZMod ((p ^ k - 1) * t))) x).toAdd =
      (ξ : GaloisField p k) ^ n * x.toAdd := by
  have _ : NeZero ((p ^ k - 1) * t) := ⟨(Nat.mul_pos (hξ ▸ orderOf_pos ξ) (by omega)).ne'⟩
  have hξp : (ξ : GaloisField p k) ^ ((p ^ k - 1) * t) = 1 := by
    rw [pow_mul, ← Units.val_pow_eq_pow_val, ← hξ, pow_orderOf_eq_one, Units.val_one, one_pow]
  change ((fieldScaleAut ξ ^ (n : ZMod ((p ^ k - 1) * t)).val) x).toAdd = _
  rw [fieldScaleAut_pow_toAdd, ZMod.val_natCast, pow_mod_eq_one_mg hξp]

private lemma multigraphAct_ofAdd_int_toAdd {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (m : ℤ)
    (x : Multiplicative (GaloisField p k)) :
    (multigraphAct p k t ht ξ hξ (Multiplicative.ofAdd (m : ZMod ((p ^ k - 1) * t))) x).toAdd =
      ((ξ ^ m : (GaloisField p k)ˣ) : GaloisField p k) * x.toAdd := by
  have hpos : 0 < (p ^ k - 1) * t := Nat.mul_pos (hξ ▸ orderOf_pos ξ) (by omega)
  have _ : NeZero ((p ^ k - 1) * t) := ⟨hpos.ne'⟩
  let r : ℕ := (m % (((p ^ k - 1) * t : ℕ) : ℤ)).toNat
  have hrZ : (r : ℤ) = m % (((p ^ k - 1) * t : ℕ) : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
  have hm_cast : (m : ZMod ((p ^ k - 1) * t)) = (r : ZMod ((p ^ k - 1) * t)) := by
    rw [← Int.cast_natCast, hrZ]; exact (ZMod.intCast_mod m ((p ^ k - 1) * t)).symm
  have hξr : (ξ ^ m : (GaloisField p k)ˣ) = ξ ^ r := by
    have hξp : ξ ^ ((p ^ k - 1) * t) = 1 := by rw [pow_mul, ← hξ, pow_orderOf_eq_one, one_pow]
    conv_lhs => rw [← Int.mul_ediv_add_emod m (((p ^ k - 1) * t : ℕ) : ℤ)]
    rw [zpow_add, zpow_mul, zpow_natCast, hξp, one_zpow, one_mul, ← hrZ, zpow_natCast]
  rw [hm_cast, multigraphAct_ofAdd_nat_toAdd, hξr, Units.val_pow_eq_pow_val]

private lemma multigraphAct_cShift {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (m : ℤ) :
    multigraphAct p k t ht ξ hξ (Multiplicative.ofAdd (cShift (p ^ k) t m)) = 1 := by
  ext x
  rw [multigraphAct_ofAdd_int_toAdd, zpow_mul, zpow_natCast, ← hξ, pow_orderOf_eq_one, one_zpow,
    Units.val_one, one_mul]; rfl

/-- Cardinality of `MultigraphModelGroup` equals `p ^ k * (p ^ k - 1) * t`. -/
theorem card_multigraphModelGroup {p k t : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (ht : 1 ≤ t)
    (ξ : (GaloisField p k)ˣ) (hξ : orderOf ξ = p ^ k - 1) :
    Nat.card (MultigraphModelGroup p k t ht ξ hξ) = p ^ k * (p ^ k - 1) * t := by
  have _ : NeZero ((p ^ k - 1) * t) := ⟨(Nat.mul_pos (hξ ▸ orderOf_pos ξ) (by omega)).ne'⟩
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod,
    Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
    GaloisField.card p k (by omega), Nat.card_zmod, mul_assoc]

private lemma model_inr_zpow {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (m : ℤ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod ((p ^ k - 1) * t))) :
      MultigraphModelGroup p k t ht ξ hξ) ^ m =
      SemidirectProduct.inr (Multiplicative.ofAdd (m : ZMod ((p ^ k - 1) * t))) := by
  rw [← map_zpow]; congr 1; exact Multiplicative.toAdd.injective (by simp)

private lemma model_inr_pow {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (n : ℕ) :
    (SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod ((p ^ k - 1) * t))) :
      MultigraphModelGroup p k t ht ξ hξ) ^ n =
      SemidirectProduct.inr (Multiplicative.ofAdd (n : ZMod ((p ^ k - 1) * t))) := by
  rw [← zpow_natCast, model_inr_zpow, Int.cast_natCast]

private lemma model_mul_inr {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1)
    (v : GaloisField p k) (a b : ZMod ((p ^ k - 1) * t)) :
    (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd a⟩ : MultigraphModelGroup p k t ht ξ hξ) *
      SemidirectProduct.inr (Multiplicative.ofAdd b) =
      ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd (a + b)⟩ :=
  SemidirectProduct.ext (by simp) (by simp)

private lemma model_conj_y {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (i : ℕ)
    (v : GaloisField p k) (z : ZMod ((p ^ k - 1) * t)) :
    let yM : MultigraphModelGroup p k t ht ξ hξ := SemidirectProduct.inr (Multiplicative.ofAdd 1)
    yM ^ i * ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd z⟩ * (yM ^ i)⁻¹ =
      ⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i * v), Multiplicative.ofAdd z⟩ := by
  intro yM; rw [model_inr_pow]
  have hinv : (SemidirectProduct.inr (Multiplicative.ofAdd (i : ZMod ((p ^ k - 1) * t))) :
      MultigraphModelGroup p k t ht ξ hξ)⁻¹ =
      SemidirectProduct.inr (Multiplicative.ofAdd (-(i : ZMod ((p ^ k - 1) * t)))) := by
    rw [← map_inv]; rfl
  rw [hinv]
  have hstep : (SemidirectProduct.inr (Multiplicative.ofAdd (i : ZMod ((p ^ k - 1) * t))) :
      MultigraphModelGroup p k t ht ξ hξ) * ⟨Multiplicative.ofAdd v, Multiplicative.ofAdd z⟩ =
      ⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i * v),
        Multiplicative.ofAdd ((i : ZMod _) + z)⟩ :=
    SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
      change (0 : GaloisField p k) + (multigraphAct p k t ht ξ hξ
        (Multiplicative.ofAdd (i : ZMod _)) (Multiplicative.ofAdd v)).toAdd =
        (ξ : GaloisField p k) ^ i * v
      rw [zero_add, multigraphAct_ofAdd_nat_toAdd, toAdd_ofAdd])
      (Multiplicative.toAdd.injective (by simp))
  rw [hstep, model_mul_inr]; congr 2; ring

private lemma model_mul_central {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1)
    (v₁ v₂ : GaloisField p k) (d₁ d₂ : ℤ) :
    (⟨Multiplicative.ofAdd v₁, Multiplicative.ofAdd (cShift (p ^ k) t d₁)⟩ :
      MultigraphModelGroup p k t ht ξ hξ) *
    ⟨Multiplicative.ofAdd v₂, Multiplicative.ofAdd (cShift (p ^ k) t d₂)⟩ =
    ⟨Multiplicative.ofAdd (v₁ + v₂), Multiplicative.ofAdd (cShift (p ^ k) t (d₁ + d₂))⟩ :=
  SemidirectProduct.ext (Multiplicative.toAdd.injective <| by
    simp only [SemidirectProduct.mul_left, toAdd_mul, multigraphAct_cShift, MulAut.one_apply,
      toAdd_ofAdd])
    (Multiplicative.toAdd.injective <| by
      simp only [SemidirectProduct.mul_right, toAdd_mul, toAdd_ofAdd, cShift]; push_cast; ring)

private lemma model_pow_central {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (v : GaloisField p k) (d : ℤ) (n : ℕ) :
    (⟨Multiplicative.ofAdd v, Multiplicative.ofAdd (cShift (p ^ k) t d)⟩ :
      MultigraphModelGroup p k t ht ξ hξ) ^ n =
      ⟨Multiplicative.ofAdd ((n : GaloisField p k) * v),
        Multiplicative.ofAdd (cShift (p ^ k) t (d * n))⟩ := by
  induction n with
  | zero => exact SemidirectProduct.ext (by simp) (by simp [cShift])
  | succ n ih =>
    rw [pow_succ', ih, model_mul_central]
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp; ring))
      (Multiplicative.toAdd.injective (by simp [cShift]; ring))

private lemma model_x_pow_coords {p k t : ℕ} [Fact p.Prime] (ht : 1 ≤ t)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) (r : ℤ) (n : ℕ) :
    ((⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (r : ZMod ((p ^ k - 1) * t))⟩ :
        MultigraphModelGroup p k t ht ξ hξ) ^ n).left.toAdd =
      ∑ j ∈ Finset.range n, ((ξ ^ r : (GaloisField p k)ˣ) : GaloisField p k) ^ j ∧
    ((⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (r : ZMod ((p ^ k - 1) * t))⟩ :
        MultigraphModelGroup p k t ht ξ hξ) ^ n).right =
      Multiplicative.ofAdd ((r * n : ℤ) : ZMod ((p ^ k - 1) * t)) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', SemidirectProduct.mul_left, SemidirectProduct.mul_right, toAdd_mul,
      multigraphAct_ofAdd_int_toAdd, ih.1, ih.2]
    refine ⟨?_, Multiplicative.toAdd.injective (by simp; ring)⟩
    simp only [toAdd_ofAdd, Finset.mul_sum, Finset.sum_range_succ']
    rw [pow_zero, add_comm (1 : GaloisField p k)]
    exact congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ (pow_succ' _ j).symm)

private lemma neg_one_eq_one_gf {p k : ℕ} [Fact p.Prime] (heven : Even (p ^ k)) :
    (-1 : GaloisField p k) = 1 := by
  have hp2 : p = 2 := prime_eq_two_of_even_pow heven; subst hp2; exact CharTwo.neg_eq _

private lemma xi_pow_half_eq_neg_one {p k : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    (hodd : ¬ Even (p ^ k)) {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) :
    ξ ^ ((p ^ k - 1) / 2) = -1 := by
  have h2div : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by
    obtain ⟨m, hm⟩ := Nat.not_even_iff_odd.mp hodd; omega
  have hsq : ((ξ ^ ((p ^ k - 1) / 2) : (GaloisField p k)ˣ) : GaloisField p k) ^ 2 = 1 := by
    have : (ξ ^ ((p ^ k - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, h2div, ← hξ, pow_orderOf_eq_one]
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val this
  have hne1 : ξ ^ ((p ^ k - 1) / 2) ≠ 1 := fun h1 ↦ by
    have := Nat.le_of_dvd (by omega) (hξ ▸ orderOf_dvd_of_pow_eq_one h1); omega
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · exact absurd (Units.ext h1) hne1
  · exact Units.ext hm1

private def modelShiftS (p k t : ℕ) (c : ℤ) : ℤ :=
  if Even (p ^ k) then
    if (c : ZMod t) = 0 then 0 else ((p ^ k - 1 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ)
  else
    (((p ^ k - 1) / 2 : ℕ) : ℤ) * (t : ℤ)

private lemma cShift_congr {q t : ℕ} {u v : ℤ} (huv : (u : ZMod t) = (v : ZMod t)) :
    cShift q t u = cShift q t v := by
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v u t).mp huv.symm
  rw [cShift, cShift, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨m, ?_⟩
  have hsub : u - v = (t : ℤ) * m := by linarith
  calc ((q - 1 : ℕ) : ℤ) * u - ((q - 1 : ℕ) : ℤ) * v = ((q - 1 : ℕ) : ℤ) * (u - v) := by ring
    _ = (((q - 1) * t : ℕ) : ℤ) * m := by rw [hsub]; push_cast; ring

private lemma multigraphModelRelEval {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)
    (w : FreeGroup (Fin 2))
    (hw : w ∈ multigraphRelators p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e) :
    FreeGroup.lift
      ![(⟨Multiplicative.ofAdd 1,
          Multiplicative.ofAdd ((modelShiftS p k t c - 1 : ℤ) : ZMod ((p ^ k - 1) * t))⟩ :
          MultigraphModelGroup p k t hadm.one_le ξ hξ),
        SemidirectProduct.inr (Multiplicative.ofAdd 1)] w = 1 := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq; have ht : 1 ≤ t := hadm.one_le
  have hadm' := (isAdmissibleMultigraphParams_iff p k t _ a b c e).mp hadm
  have _ : NeZero ((p ^ k - 1) * t) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  set μ := minpoly (ZMod p) (ξ : GaloisField p k)
  have hμ : IsMonicPrimitivePoly p k μ := isMonicPrimitivePoly_minpoly hk hξ
  set M := MultigraphModelGroup p k t ht ξ hξ
  set s : ℤ := modelShiftS p k t c; set r : ℤ := s - 1
  set yM : M := SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod ((p ^ k - 1) * t)))
  set xM : M := ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (r : ZMod ((p ^ k - 1) * t))⟩
  set yqM : M := if Even (p ^ k) then 1 else yM ^ ((p ^ k - 1) / 2)
  have hxyM : xM * yM =
      ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (s : ZMod ((p ^ k - 1) * t))⟩ := by
    rw [show xM * yM = ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd ((r : ZMod _) + 1)⟩ from
      model_mul_inr ht hξ 1 r 1]; simp [r]
  have hξ_s : ξ ^ s = -1 := by
    dsimp only [s, modelShiftS]; split_ifs with hev hc0
    · rw [zpow_zero]; exact Units.ext (neg_one_eq_one_gf hev).symm
    · rw [zpow_mul, zpow_natCast, zpow_natCast, ← hξ, pow_orderOf_eq_one, one_pow]
      exact Units.ext (neg_one_eq_one_gf hev).symm
    · rw [zpow_mul, zpow_natCast, zpow_natCast, xi_pow_half_eq_neg_one hq hev hξ]
      have hodd_t : Odd t := by have h := hadm'.2.2; simp only [hev, ↓reduceIte] at h; exact h.1
      exact hodd_t.neg_one_pow
  have h2s_zero : ((2 * s : ℤ) : ZMod ((p ^ k - 1) * t)) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; dsimp only [s, modelShiftS]; split_ifs with hev hc0
    · exact dvd_zero _
    · have ht_ev : Even t := by
        have h := hadm'.2.2; simp only [hev, ↓reduceIte] at h
        exact h.2.elim (fun h1 ↦ absurd h1.2 hc0) (fun h2 ↦ h2.1)
      obtain ⟨m, rfl⟩ := ht_ev
      exact ⟨1, by rw [show (m + m) / 2 = m by omega]; push_cast; ring⟩
    · obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hev
      exact ⟨1, by rw [show (p ^ k - 1) / 2 = u by omega, show p ^ k - 1 = 2 * u by omega]
                   push_cast; ring⟩
  have hxyM_sq : (xM * yM) ^ 2 = 1 := by
    rw [hxyM, sq]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · change (1 : GaloisField p k) + (multigraphAct p k t ht ξ hξ
        (Multiplicative.ofAdd (s : ZMod _)) (Multiplicative.ofAdd 1)).toAdd = 0
      rw [multigraphAct_ofAdd_int_toAdd, hξ_s]; simp
    · change (s : ZMod ((p ^ k - 1) * t)) + (s : ZMod ((p ^ k - 1) * t)) = 0
      rw [show (s : ZMod ((p ^ k - 1) * t)) + s = ((2 * s : ℤ) : ZMod ((p ^ k - 1) * t)) by
        push_cast; ring, h2s_zero]
  set d : ℤ := if Even (p ^ k) then (if (c : ZMod t) = 0 then 0 else ((t / 2 : ℕ) : ℤ))
    else (((t + 1) / 2 : ℕ) : ℤ)
  have hs_shift : ((s + (if Even (p ^ k) then (0 : ℤ) else ((p ^ k - 1) / 2 : ℕ)) : ℤ) :
      ZMod ((p ^ k - 1) * t)) = cShift (p ^ k) t d := by
    dsimp only [s, d, modelShiftS, cShift]; split_ifs with hev hc0
    · simp
    · simp
    · obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hev
      have hodd_t : Odd t := by have h := hadm'.2.2; simp only [hev, ↓reduceIte] at h; exact h.1
      obtain ⟨m, rfl⟩ := hodd_t
      rw [show (p ^ k - 1) / 2 = u by omega, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show p ^ k - 1 = 2 * u by omega]; push_cast; ring
  have htransM : xM * yM * yqM =
      ⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (cShift (p ^ k) t d)⟩ := by
    rw [hxyM]; dsimp only [yqM]; split_ifs with hev
    · rw [mul_one]; congr 2; simpa [hev] using hs_shift
    · rw [model_inr_pow, model_mul_inr]; congr 2
      have h := hs_shift
      simp only [hev, ↓reduceIte] at h
      rw [← h, Int.cast_add, Int.cast_natCast]
  have hconjM : ∀ i : ℕ, yM ^ i * (xM * yM * yqM) * (yM ^ i)⁻¹ =
      ⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i),
        Multiplicative.ofAdd (cShift (p ^ k) t d)⟩ := fun i ↦ by
    rw [htransM, model_conj_y, mul_one]
  have hfX : FreeGroup.lift ![xM, yM] fgX = xM := FreeGroup.lift_apply_of
  have hfY : FreeGroup.lift ![xM, yM] fgY = yM := FreeGroup.lift_apply_of
  have hfYq : FreeGroup.lift ![xM, yM] (fgYq (p ^ k)) = yqM := by
    change FreeGroup.lift ![xM, yM] (if Even (p ^ k) then 1 else fgY ^ ((p ^ k - 1) / 2)) = yqM
    dsimp only [yqM]; split_ifs <;> simp [hfY]
  have hyM_zpow : ∀ u : ℤ, yM ^ ((1 - (p ^ k : ℤ)) * u) =
      SemidirectProduct.inr (Multiplicative.ofAdd (-(cShift (p ^ k) t u))) := fun u ↦ by
    rw [model_inr_zpow]; congr 2; rw [cShift, ← Int.cast_neg]
    congr 1; zify [show 1 ≤ p ^ k by omega]; ring
  rcases hw with (rfl | rfl | rfl | rfl | rfl | rfl) | ⟨i, hi1, hik, rfl⟩
  · rw [map_pow, hfY, model_inr_pow, ZMod.natCast_self]; rfl
  · rw [map_pow, map_mul, hfX, hfY, hxyM_sq]
  · rw [map_rcomm, map_pow, hfX, hfY, rcomm_eq_one_iff_commute, model_inr_pow, Commute, SemiconjBy,
      model_mul_inr]
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_)
      (Multiplicative.toAdd.injective ?_)
    · change (1 : GaloisField p k) = (0 : GaloisField p k) + (multigraphAct p k t ht ξ hξ
        (Multiplicative.ofAdd ((p ^ k - 1 : ℕ) : ZMod _)) (Multiplicative.ofAdd 1)).toAdd
      have hact1 : multigraphAct p k t ht ξ hξ
          (Multiplicative.ofAdd ((p ^ k - 1 : ℕ) : ZMod ((p ^ k - 1) * t))) = 1 := by
        simpa [cShift] using multigraphAct_cShift ht hξ 1
      rw [zero_add, hact1, MulAut.one_apply, toAdd_ofAdd]
    · change (r : ZMod ((p ^ k - 1) * t)) + ((p ^ k - 1 : ℕ) : ZMod _) =
        ((p ^ k - 1 : ℕ) : ZMod _) + (r : ZMod _); ring
  · rw [map_mul, map_pow, map_zpow, hfX, hfY, hyM_zpow]
    have hξr : ξ ^ r = -ξ⁻¹ := by dsimp only [r]; rw [zpow_sub_one, hξ_s, neg_one_mul]
    have ha_ne1 : ((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) ≠ 1 := fun h1 ↦ by
      have hξm1 : ξ = -1 := by
        have h : (-ξ⁻¹ : (GaloisField p k)ˣ) = 1 := Units.ext h1
        calc ξ = (ξ⁻¹)⁻¹ := (inv_inv ξ).symm
          _ = (-(-ξ⁻¹))⁻¹ := by simp
          _ = (-1)⁻¹ := by rw [h]
          _ = -1 := by simp
      have := Nat.le_of_dvd (by decide)
        (orderOf_dvd_of_pow_eq_one (by rw [hξm1]; simp : ξ ^ 2 = 1)); omega
    have hpow_ell : ((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k) ^ expectedFaceLen (p ^ k) =
        1 := by
      have h1 : (affineU ξ) ^ expectedFaceLen (p ^ k) = 1 :=
        orderOf_affineU hξ ▸ pow_orderOf_eq_one _
      have h2 := congrArg (fun g : AffineGroup (GaloisField p k) ↦ (g.right : GaloisField p k)) h1
      rw [(affineU_pow_coords ξ _).2] at h2; simpa [Units.val_pow_eq_pow_val] using h2
    have hgeom : ∑ j ∈ Finset.range (expectedFaceLen (p ^ k)),
        ((ξ ^ r : (GaloisField p k)ˣ) : GaloisField p k) ^ j = 0 := by
      rw [hξr]
      have hg := geom_sum_mul ((-ξ⁻¹ : (GaloisField p k)ˣ) : GaloisField p k)
        (expectedFaceLen (p ^ k))
      rw [hpow_ell, sub_self] at hg
      exact (mul_eq_zero.mp hg).resolve_right (sub_ne_zero.mpr ha_ne1)
    have hr_ell : ((r * (expectedFaceLen (p ^ k) : ℤ) : ℤ) : ZMod ((p ^ k - 1) * t)) =
        cShift (p ^ k) t a := by
      have hbranch := hadm'.2.2
      by_cases hev : Even (p ^ k)
      · simp only [hev, ↓reduceIte] at hbranch; rw [expectedFaceLen_of_even hev (by omega)]
        rcases hbranch.2 with ⟨ha', hc'⟩ | ⟨ht_ev, ha', hc'⟩
        · have hs0 : s = 0 := by simp [s, modelShiftS, hev, hc']
          rw [show ((r * ((p ^ k - 1 : ℕ) : ℤ) : ℤ) : ZMod ((p ^ k - 1) * t)) =
              cShift (p ^ k) t (-1) by simp only [r, hs0, cShift]; congr 1; ring]
          exact cShift_congr (by simpa using ha'.symm)
        · by_cases hc0 : (c : ZMod t) = 0
          · obtain ⟨m, htm⟩ := ht_ev
            have hhalf0 : ((m : ℕ) : ZMod (m + m)) = 0 := by
              have h := hc'.symm.trans hc0; rw [htm, show (m + m) / 2 = m by omega] at h; exact h
            have hd := (ZMod.natCast_eq_zero_iff m (m + m)).mp hhalf0
            by_cases hm0 : m = 0
            · omega
            · have := Nat.le_of_dvd (by omega) hd; omega
          · have hs1 : s = ((p ^ k - 1 : ℕ) : ℤ) * ((t / 2 : ℕ) : ℤ) := by
              simp [s, modelShiftS, hev, hc0]
            obtain ⟨m, htm⟩ := ht_ev
            obtain ⟨u, hu⟩ : Odd (p ^ k - 1) := by obtain ⟨u, hu⟩ := hev; exact ⟨u - 1, by omega⟩
            have hmod_r : ((r * ((p ^ k - 1 : ℕ) : ℤ) : ℤ) : ZMod ((p ^ k - 1) * t)) =
                cShift (p ^ k) t (((t / 2 : ℕ) : ℤ) - 1) := by
              rw [cShift, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
              refine ⟨u, ?_⟩
              rw [show r = s - 1 from rfl, hs1, show t / 2 = m by omega, htm]
              have hq1 : ((p ^ k - 1 : ℕ) : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
              calc (((p ^ k - 1 : ℕ) : ℤ) * (m : ℤ) - 1) * ((p ^ k - 1 : ℕ) : ℤ) -
                    ((p ^ k - 1 : ℕ) : ℤ) * ((m : ℤ) - 1)
                  = ((p ^ k - 1 : ℕ) : ℤ) * (m : ℤ) * (((p ^ k - 1 : ℕ) : ℤ) - 1) := by ring
                _ = (((p ^ k - 1) * (m + m) : ℕ) : ℤ) * (u : ℤ) := by
                    conv_lhs => rhs; rw [hq1]
                    push_cast; ring
            rw [hmod_r]
            exact cShift_congr
              (by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one]; exact ha'.symm)
      · simp only [hev, ↓reduceIte] at hbranch
        have hmod4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by
          obtain ⟨u, hu⟩ := Nat.not_even_iff_odd.mp hev; omega
        rcases hmod4 with h1 | h3
        · have ha_eq : (a : ZMod t) = -1 := by
            have h := hbranch.2.1; simp only [show p ^ k % 4 ≠ 3 by omega, ↓reduceIte] at h; exact h
          rw [expectedFaceLen_of_mod_four_eq_one h1]
          have hmod_r : ((r * ((p ^ k - 1 : ℕ) : ℤ) : ℤ) : ZMod ((p ^ k - 1) * t)) =
              cShift (p ^ k) t (-1) := by
            rw [cShift, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
            set v := (p ^ k - 1) / 4; refine ⟨2 * v, ?_⟩
            rw [show r = s - 1 from rfl,
              show s = (((p ^ k - 1) / 2 : ℕ) : ℤ) * (t : ℤ) by simp [s, modelShiftS, hev],
              show (p ^ k - 1) / 2 = 2 * v by omega, show p ^ k - 1 = 4 * v by omega]
            push_cast; ring
          rw [hmod_r]; exact cShift_congr (by simpa using ha_eq.symm)
        · have ha_eq : (a : ZMod t) = (((t - 1) / 2 : ℕ) : ZMod t) := by
            have h := hbranch.2.1; simp only [h3, ↓reduceIte] at h; exact h
          rw [expectedFaceLen_of_mod_four_eq_three h3 (by omega)]
          have hmod_r : ((r * (((p ^ k - 1) / 2 : ℕ) : ℤ) : ℤ) : ZMod ((p ^ k - 1) * t)) =
              cShift (p ^ k) t (((t - 1) / 2 : ℕ) : ℤ) := by
            rw [cShift, ← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
            set v := (p ^ k - 3) / 4; obtain ⟨m, rfl⟩ := hbranch.1; refine ⟨v, ?_⟩
            rw [show r = s - 1 from rfl,
              show s = (((p ^ k - 1) / 2 : ℕ) : ℤ) * ((2 * m + 1 : ℕ) : ℤ) by
                simp [s, modelShiftS, hev],
              show (p ^ k - 1) / 2 = 2 * v + 1 by omega, show p ^ k - 1 = 4 * v + 2 by omega,
              show (2 * m + 1 - 1) / 2 = m by omega]
            push_cast; ring
          rw [hmod_r]; exact cShift_congr (by rw [Int.cast_natCast]; exact ha_eq.symm)
    have hxpow : xM ^ expectedFaceLen (p ^ k) =
        ⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd (cShift (p ^ k) t a)⟩ := by
      refine SemidirectProduct.ext (Multiplicative.toAdd.injective ?_) ?_
      · rw [(model_x_pow_coords ht hξ r (expectedFaceLen (p ^ k))).1, hgeom, toAdd_ofAdd]
      · rw [(model_x_pow_coords ht hξ r (expectedFaceLen (p ^ k))).2, hr_ell]
    rw [hxpow, model_mul_inr]
    exact SemidirectProduct.ext (by simp) (Multiplicative.toAdd.injective (by simp))
  · rw [map_mul, map_pow, map_mul, map_mul, map_zpow, hfX, hfY, hfYq, htransM,
      model_pow_central ht hξ 1 d p, hyM_zpow, model_mul_inr]
    have hdp_b : ((d * (p : ℤ) : ℤ) : ZMod t) = (b : ZMod t) := by
      have hbranch := hadm'.2.2
      by_cases hev : Even (p ^ k)
      · simp only [hev, ↓reduceIte] at hbranch; have hp2 : p = 2 := prime_eq_two_of_even_pow hev
        rw [hbranch.1]; dsimp only [d]; simp only [hev, ↓reduceIte]; split_ifs with hc0
        · simp
        · have ht_ev : Even t := hbranch.2.elim (fun h1 ↦ absurd h1.2 hc0) (fun h2 ↦ h2.1)
          obtain ⟨m, rfl⟩ := ht_ev; rw [show (m + m) / 2 = m by omega, hp2]
          have h2m : ((m + m : ℕ) : ZMod (m + m)) = 0 := ZMod.natCast_self _
          push_cast at h2m ⊢; linear_combination h2m
      · simp only [hev, ↓reduceIte] at hbranch
        obtain ⟨m, rfl⟩ := hbranch.1; obtain ⟨u, hu⟩ := odd_prime_of_not_even_pow hk hev
        rw [hbranch.2.2.1]; dsimp only [d]; simp only [hev, ↓reduceIte]
        rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega,
          show (p + (2 * m + 1)) / 2 = u + m + 1 by omega]
        have h2m1 : ((2 * m + 1 : ℕ) : ZMod (2 * m + 1)) = 0 := ZMod.natCast_self _
        have hpZ : (p : ZMod (2 * m + 1)) = 2 * (u : ZMod (2 * m + 1)) + 1 := by
          have := congrArg (Nat.cast (R := ZMod (2 * m + 1))) hu; push_cast at this; exact this
        push_cast at h2m1 ⊢; rw [hpZ]; linear_combination (u : ZMod (2 * m + 1)) * h2m1
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by simp))
      (Multiplicative.toAdd.injective (by simp [cShift_congr hdp_b]))
  · rw [map_mul, map_zpow, hfY, hyM_zpow]
    have hterm : ∀ i : ℕ,
        FreeGroup.lift ![xM, yM]
          ((fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val) =
        ⟨Multiplicative.ofAdd (((μ.coeff i).val : GaloisField p k) * (ξ : GaloisField p k) ^ i),
          Multiplicative.ofAdd (cShift (p ^ k) t (d * ((μ.coeff i).val : ℤ)))⟩ := fun i ↦ by
      rw [map_pow, map_mul, map_mul, map_inv, map_pow, map_mul, map_mul, hfX, hfY, hfYq,
        hconjM i, model_pow_central]
    have hlist_prod : ∀ n : ℕ,
        ((List.range n).map fun i ↦
          (⟨Multiplicative.ofAdd
              (((μ.coeff i).val : GaloisField p k) * (ξ : GaloisField p k) ^ i),
            Multiplicative.ofAdd (cShift (p ^ k) t (d * ((μ.coeff i).val : ℤ)))⟩ : M)).prod =
        ⟨Multiplicative.ofAdd (∑ i ∈ Finset.range n,
            ((μ.coeff i).val : GaloisField p k) * (ξ : GaloisField p k) ^ i),
          Multiplicative.ofAdd
            (cShift (p ^ k) t (d * ((∑ i ∈ Finset.range n, (μ.coeff i).val : ℕ) : ℤ)))⟩ := by
      intro n; induction n with
      | zero => exact SemidirectProduct.ext (by simp) (by simp [cShift])
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
          List.prod_singleton, ih, Finset.sum_range_succ, Finset.sum_range_succ, model_mul_central]
        congr 2; simp only [cShift]; push_cast; ring
    have hW_eval : FreeGroup.lift ![xM, yM] (fgW p k μ) =
        ⟨Multiplicative.ofAdd (Polynomial.aeval (ξ : GaloisField p k) μ),
          Multiplicative.ofAdd (cShift (p ^ k) t (d * (coeffLiftSum k μ : ℤ)))⟩ := by
      change FreeGroup.lift ![xM, yM] (fgY ^ k * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ k)⁻¹ *
          ((List.range k).map fun i ↦
            (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val).prod) = _
      rw [map_mul, map_mul, map_mul, map_inv, map_pow, map_mul, map_mul, hfX, hfY, hfYq,
        hconjM k, map_list_prod, List.map_map]
      have hmap_eq : ((List.range k).map ((FreeGroup.lift ![xM, yM]) ∘ fun i ↦
            (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val)) =
          ((List.range k).map fun i ↦
            (⟨Multiplicative.ofAdd
                (((μ.coeff i).val : GaloisField p k) * (ξ : GaloisField p k) ^ i),
              Multiplicative.ofAdd (cShift (p ^ k) t (d * ((μ.coeff i).val : ℤ)))⟩ : M)) :=
        List.map_congr_left fun i _ ↦ hterm i
      rw [hmap_eq, hlist_prod k, model_mul_central]
      refine SemidirectProduct.ext (congrArg Multiplicative.ofAdd ?_)
        (congrArg Multiplicative.ofAdd (by rw [coeffLiftSum_def, cShift, cShift]; push_cast; ring))
      rw [Polynomial.aeval_eq_sum_range, hμ.2.1, Finset.sum_range_succ,
        show μ.coeff k = 1 by rw [← hμ.2.1]; exact hμ.1.coeff_natDegree, one_smul, add_comm]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.smul_def]; have _ : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
      have hcast : algebraMap (ZMod p) (GaloisField p k) (μ.coeff i) =
          ((μ.coeff i).val : GaloisField p k) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val (μ.coeff i)]
        exact map_natCast (algebraMap (ZMod p) (GaloisField p k)) _
      rw [hcast]
    have hdc_eq : ((d * (coeffLiftSum k μ : ℤ) : ℤ) : ZMod t) = (c : ZMod t) := by
      have hbranch := hadm'.2.2
      by_cases hev : Even (p ^ k)
      · simp only [hev, ↓reduceIte] at hbranch; dsimp only [d]; simp only [hev, ↓reduceIte]
        split_ifs with hc0
        · simp [hc0]
        · have hspec : Even t ∧ (c : ZMod t) = ((t / 2 : ℕ) : ZMod t) :=
            hbranch.2.elim (fun h1 ↦ absurd h1.2 hc0) (fun h2 ↦ ⟨h2.1, h2.2.2⟩)
          obtain ⟨m, rfl⟩ := hspec.1
          obtain ⟨u, hu⟩ := odd_coeffLiftSum_of_even_primePow hq hev hμ
          rw [hspec.2, show (m + m) / 2 = m by omega, hu]
          have h2m : ((m + m : ℕ) : ZMod (m + m)) = 0 := ZMod.natCast_self _
          push_cast at h2m ⊢; linear_combination (u : ZMod (m + m)) * h2m
      · simp only [hev, ↓reduceIte] at hbranch; dsimp only [d]; simp only [hev, ↓reduceIte]
        rw [hbranch.2.2.2, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, mul_comm]
    rw [hW_eval, show Polynomial.aeval (ξ : GaloisField p k) μ = 0 from minpoly.aeval _ _,
      model_mul_inr]
    exact SemidirectProduct.ext (by simp)
      (Multiplicative.toAdd.injective (by simp [cShift_congr hdc_eq]))
  · rw [map_mul, map_rcomm, map_mul, map_mul, map_mul, map_mul, map_inv, map_pow, map_mul,
      map_mul, map_zpow, hfX, hfY, hfYq, htransM, model_conj_y, mul_one, hyM_zpow]
    have hcomm : Commute
        (⟨Multiplicative.ofAdd 1, Multiplicative.ofAdd (cShift (p ^ k) t d)⟩ : M)
        (⟨Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i),
          Multiplicative.ofAdd (cShift (p ^ k) t d)⟩ : M) := by
      rw [Commute, SemiconjBy, model_mul_central, model_mul_central, add_comm (1 : GaloisField p k)]
    rw [(rcomm_eq_one_iff_commute _ _).mpr hcomm, one_mul,
      cShift_congr (v := (0 : ℤ)) (by simpa using hadm'.2.1 i hi1 hik), cShift, mul_zero,
      Int.cast_zero, neg_zero]
    exact SemidirectProduct.ext rfl rfl

/-- Explicit presentation isomorphism between `PresentedGroup (multigraphRelators ...)` and
`MultigraphModelGroup` for every admissible parameter tuple `(p, k, t, μ, a, b, c, e)` with
`p ^ k > 4`, sending `of 1` to `inr (ofAdd 1)`. -/
noncomputable def multigraphPresentedMulEquivModel {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1)
    {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e) :
    PresentedGroup (multigraphRelators p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e) ≃*
      MultigraphModelGroup p k t hadm.one_le ξ hξ :=
  have hk : 1 ≤ k := one_le_k_of_four_lt hq; have ht : 1 ≤ t := hadm.one_le
  have _ : NeZero ((p ^ k - 1) * t) := ⟨(Nat.mul_pos (by omega) (by omega)).ne'⟩
  let M := MultigraphModelGroup p k t ht ξ hξ
  let xM : M := ⟨Multiplicative.ofAdd 1,
    Multiplicative.ofAdd ((modelShiftS p k t c - 1 : ℤ) : ZMod ((p ^ k - 1) * t))⟩
  let yM : M := SemidirectProduct.inr (Multiplicative.ofAdd 1)
  let φ : PresentedGroup (multigraphRelators p k t
      (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e) →* M :=
    PresentedGroup.toGroup (multigraphModelRelEval hq hξ hadm)
  have hφ_surj : Function.Surjective φ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff]; intro g _
    have hxM : xM ∈ φ.range := ⟨PresentedGroup.of 0, PresentedGroup.toGroup.of _⟩
    have hyM : yM ∈ φ.range := ⟨PresentedGroup.of 1, PresentedGroup.toGroup.of _⟩
    have hR : ∀ z : Multiplicative (ZMod ((p ^ k - 1) * t)),
        (SemidirectProduct.inr z : M) ∈ φ.range := fun z ↦ by
      rw [show (SemidirectProduct.inr z : M) = yM ^ z.toAdd.val by
        rw [model_inr_pow, ZMod.natCast_zmod_val]; rfl]
      exact pow_mem hyM _
    have hinl1 : (SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField p k)) : M) ∈
        φ.range := by
      have h1 : xM * SemidirectProduct.inr (Multiplicative.ofAdd
          (-((modelShiftS p k t c - 1 : ℤ) : ZMod ((p ^ k - 1) * t)))) =
          SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField p k)) := by
        rw [model_mul_inr]; exact SemidirectProduct.ext rfl (by simp)
      rw [← h1]; exact mul_mem hxM (hR _)
    have hinl_pow : ∀ i : ℕ,
        (SemidirectProduct.inl (Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i)) : M) ∈ φ.range :=
      fun i ↦ by
        have hconj : yM ^ i * SemidirectProduct.inl (Multiplicative.ofAdd (1 : GaloisField p k)) *
            (yM ^ i)⁻¹ =
            SemidirectProduct.inl (Multiplicative.ofAdd ((ξ : GaloisField p k) ^ i)) := by
          simpa using model_conj_y ht hξ i (1 : GaloisField p k) (0 : ZMod ((p ^ k - 1) * t))
        rw [← hconj]; exact mul_mem (mul_mem (pow_mem hyM i) hinl1) (inv_mem (pow_mem hyM i))
    have hL : (SemidirectProduct.inl g.left : M) ∈ φ.range := by
      by_cases hg0 : g.left.toAdd = 0
      · rw [show g.left = 1 from Multiplicative.toAdd.injective hg0, map_one]; exact one_mem _
      · let u : (GaloisField p k)ˣ := Units.mk0 g.left.toAdd hg0
        have htop : Subgroup.zpowers ξ = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
          rw [Nat.card_zpowers, hξ, Nat.card_units, GaloisField.card p k (by omega)]
        obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers (x := ξ) (y := u)).mpr
          (htop ▸ Subgroup.mem_top u)
        have hgn : (ξ : GaloisField p k) ^ n = g.left.toAdd := by
          simpa [u, Units.val_pow_eq_pow_val] using congrArg Units.val hn
        rw [show g.left = Multiplicative.ofAdd ((ξ : GaloisField p k) ^ n) from
          Multiplicative.toAdd.injective hgn.symm]
        exact hinl_pow n
    rw [← SemidirectProduct.inl_left_mul_inr_right g]; exact mul_mem hL (hR g.right)
  have _ : (Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t
        (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a b c e)
  have hQ := multigraph_quotient_agl hk ht (isMonicPrimitivePoly_minpoly hk hξ) a b c e
  have _ : Finite (PresentedGroup (multigraphRelators p k t
      (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)) := hQ.2.2.1
  MulEquiv.ofBijective φ
    (hφ_surj.bijective_of_nat_card_le (hQ.2.2.2.1.trans (card_multigraphModelGroup hk ht ξ hξ).ge))

@[simp]
theorem multigraphPresentedMulEquivModel_of_one {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) {ξ : (GaloisField p k)ˣ} (hξ : orderOf ξ = p ^ k - 1)
    {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e) :
    multigraphPresentedMulEquivModel hq hξ hadm (PresentedGroup.of 1) =
      SemidirectProduct.inr (Multiplicative.ofAdd (1 : ZMod ((p ^ k - 1) * t))) := by
  change PresentedGroup.toGroup (multigraphModelRelEval hq hξ hadm) (PresentedGroup.of 1) = _
  exact PresentedGroup.toGroup.of _

end ExplicitModel

end Papers.arxiv_2311_09666
