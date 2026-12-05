module

public import Papers.arxiv_2311_09666.MultigraphModel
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
# Theorem 3, Erratum 2, Maps $\mathcal{M}_0, \mathcal{M}_1, \mathcal{M}_2$,
and Table 1

This module formalizes the remaining parts of Section 5 of Gyürki–Pavlíková–Širáň
(`arXiv:2311.09666`) for prime powers $q = p^k > 4$, building on `MultigraphModel`:
- **Theorem 3**: forward direction (`thm_Gpt_forward`) and converse
  (`thm_Gpt_converse`) with the repaired odd-$q$ congruence $2c \equiv S(\mu) \pmod t$ on the
  lifted coefficient sum $S(\mu) = 1 + \sum_{i < k} a_i$.
- **Erratum 2 (`erratum_thm_Gpt_odd_c`)**: compiling counterexample at $q = 5$, $t = 3$,
  $\mu(X) = X + 2$, refuting the literal formula $c \equiv \alpha(\mu)/2 \pmod t$ when
  $W(x, y; \mu)$ uses canonical coefficient lifts $a_i \in \{0, \ldots, p - 1\}$.
- The canonical orientably-regular $K_q^{(t)}$-maps `mapM0`, `mapM1`, `mapM2` on
  `PaperLib.RibbonGraph`, regularity/completeness proofs, and all five rows of Table 1 with
  Schläfli types and Euler-formula genera.

## Formalization Notes

- In Theorem 3, Part (I) and its converse assert $c \equiv \alpha(\mu)/2
  \pmod t$ for odd $q = p^k > 4$, where $\alpha(\mu) \in \{1, \ldots, p - 1\} \cup
  \{p + 1, \ldots, 2p - 1\}$ is the unique even integer congruent to the coefficient sum of $\mu$
  modulo $p$. When $W(x, y; \mu)$ is formed with canonical coefficient lifts
  $a_i \in \{0, \ldots, p - 1\}$ (sum $S(\mu) = 1 + \sum_{i=0}^{k-1} a_i$), abelianization gives
  $2c \equiv S(\mu) \pmod t$, i.e. $c \equiv S(\mu)(t + 1)/2 \pmod t$; shifting the lift sum by
  $m p$ shifts $c$ by $m b \equiv m(p + t)/2 \pmod t$, not $0 \pmod t$. At $q = 5$, $t = 3$,
  $\mu(X) = X + 2$, one has $\alpha(\mu) = 8$, $\alpha(\mu)/2 = 4 \equiv 1 \pmod 3$, yet
  $c = 4$ yields $|G| \le 20 < 60$ while $c = 0$ yields $|G| = 60$ (`erratum_thm_Gpt_odd_c`).
-/

public section

namespace Papers.arxiv_2311_09666

open PaperLib Polynomial TauCeti
open scoped PaperLib.RibbonGraph

section Helpers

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

end Helpers

/-! ### Section 4: Theorem 3 and Erratum 2 -/

section TheoremThree

private lemma zmod_mul_q_sub_one_eq_zero_iff {q t : ℕ} (hq : 2 ≤ q) (w : ℤ) :
    (((q - 1 : ℕ) * t : ℕ) : ℤ) ∣ (1 - (q : ℤ)) * w ↔ (w : ZMod t) = 0 := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd,
    show (1 - (q : ℤ)) * w = -(((q - 1 : ℕ) : ℤ) * w) by zify [show 1 ≤ q by omega]; ring,
    dvd_neg, Nat.cast_mul]
  exact mul_dvd_mul_iff_left (by omega : ((q - 1 : ℕ) : ℤ) ≠ 0)

private lemma abel_fgW {p k t : ℕ} (μ : Polynomial (ZMod p)) (a b c : ℤ) (e : ℕ → ℤ) :
    let G := PresentedGroup (multigraphRelators p k t μ a b c e)
    let x : G := PresentedGroup.of 0; let y : G := PresentedGroup.of 1
    let yq : G := if Even (p ^ k) then 1 else y ^ ((p ^ k - 1) / 2)
    Group.Abelianization.of (PresentedGroup.mk (multigraphRelators p k t μ a b c e) (fgW p k μ)) =
      Group.Abelianization.of (x * y * yq) ^ coeffLiftSum k μ := by
  intro G x y yq
  set z : Group.Abelianization G := Group.Abelianization.of (x * y * yq)
  have hconj : ∀ i : ℕ, Group.Abelianization.of (y ^ i * (x * y * yq) * (y ^ i)⁻¹) = z := fun i ↦ by
    simp only [map_mul, map_inv, map_pow, z]
    rw [mul_comm (Group.Abelianization.of y ^ i), mul_assoc, mul_inv_cancel, mul_one]
  let f : FreeGroup (Fin 2) →* Group.Abelianization G :=
    Group.Abelianization.of.comp (PresentedGroup.mk (multigraphRelators p k t μ a b c e))
  have hfX : f fgX = Group.Abelianization.of x := rfl
  have hfY : f fgY = Group.Abelianization.of y := rfl
  have hfYq : f (fgYq (p ^ k)) = Group.Abelianization.of yq := by
    change Group.Abelianization.of (PresentedGroup.mk _ (fgYq (p ^ k))) = _
    rw [mk_fgYq]
  change f (fgY ^ k * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ k)⁻¹ *
      ((List.range k).map fun i ↦
        (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val).prod) =
      z ^ coeffLiftSum k μ
  rw [map_mul, map_list_prod, List.map_map]
  have hlead : f (fgY ^ k * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ k)⁻¹) = z := by
    simp only [map_mul, map_inv, map_pow, hfX, hfY, hfYq]
    simpa [map_mul, map_inv, map_pow] using hconj k
  have hmap : ((List.range k).map (f ∘ fun i ↦
        (fgY ^ i * (fgX * fgY * fgYq (p ^ k)) * (fgY ^ i)⁻¹) ^ (μ.coeff i).val)) =
      ((List.range k).map fun i ↦ z ^ (μ.coeff i).val) :=
    List.map_congr_left fun i _ ↦ by
      simp only [Function.comp_apply, map_pow, map_mul, map_inv, hfX, hfY, hfYq]
      have hi : Group.Abelianization.of y ^ i *
          (Group.Abelianization.of x * Group.Abelianization.of y * Group.Abelianization.of yq) *
          (Group.Abelianization.of y ^ i)⁻¹ = z := by
        simpa [map_mul, map_inv, map_pow] using hconj i
      rw [hi]
  have hprod : ∀ n : ℕ, ((List.range n).map fun i ↦ z ^ (μ.coeff i).val).prod =
        z ^ (∑ i ∈ Finset.range n, (μ.coeff i).val) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, ih, Finset.sum_range_succ, pow_add]
  rw [hlead, hmap, hprod k, coeffLiftSum_def, pow_add, pow_one]

private lemma pow_odd_eq_self_of_sq_eq_one {G : Type*} [Monoid G] {g : G} (hg : g ^ 2 = 1)
    {n : ℕ} (hn : Odd n) : g ^ n = g := by
  obtain ⟨u, rfl⟩ := hn; rw [pow_succ, pow_mul, hg, one_pow, one_mul]

private lemma two_mul_eq_orderOf_of_involution {G : Type*} [Group G] {y x : G} {m N : ℕ}
    (hord : orderOf y = N) (hx_sq : x ^ 2 = 1) (hx_ne : x ≠ 1) (hm_lt : m < N) (hxm : x = y ^ m) :
    2 * m = N := by
  have h2m : N ∣ 2 * m := by
    rw [← hord]; exact orderOf_dvd_of_pow_eq_one (by rw [mul_comm, pow_mul, ← hxm, hx_sq])
  have hm_pos : 0 < m := by by_contra h0; exact hx_ne (by rw [hxm, show m = 0 by omega, pow_zero])
  obtain ⟨u, hu⟩ := h2m; have hu1 : u = 1 := by nlinarith
  rw [hu, hu1, mul_one]

private lemma multigraph_xy_ne_one {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ} :
    (PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) *
      PresentedGroup.of 1 ≠ 1 := by
  intro h1
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set G := PresentedGroup
    (multigraphRelators p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)
  have : (Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a b c e)
  let eQ : (G ⧸ Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))) ≃*
      TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) _ a b c e).trans (simplePresEquivAffine hk hξ)
  have hmap : eQ (QuotientGroup.mk ((PresentedGroup.of 0 : G) * PresentedGroup.of 1)) =
      affineU ξ * affineV ξ := by
    rw [QuotientGroup.mk_mul]
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e
        (QuotientGroup.mk (PresentedGroup.of 0) * QuotientGroup.mk (PresentedGroup.of 1))) = _
    rw [map_mul, multigraphQuotientSimpleEquiv_mk_of, multigraphQuotientSimpleEquiv_mk_of,
      map_mul, simplePresEquivAffine_of_zero, simplePresEquivAffine_of_one]
  rw [h1, QuotientGroup.mk_one, map_one] at hmap
  exact affineU_mul_affineV_ne_one ξ hmap.symm

/-- **Theorem 3 (Forward direction, repaired for odd $q$)**:
if $q = p^k > 4$, $t \ge 1$, $\mu$ is monic primitive, and
`PresentedGroup (multigraphRelators p k t μ a b c e)` has order $q(q - 1)t$, then `(p, k, t, μ,
a, b, c, e)` satisfies `IsAdmissibleMultigraphParams`. -/
theorem thm_Gpt_forward {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hcard : Nat.card (PresentedGroup (multigraphRelators p k t μ a b c e)) =
      p ^ k * (p ^ k - 1) * t) :
    IsAdmissibleMultigraphParams p k t μ a b c e := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  set x : G := PresentedGroup.of 0; set y : G := PresentedGroup.of 1
  set yq : G := if Even (p ^ k) then 1 else y ^ ((p ^ k - 1) / 2)
  set N : Subgroup G := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal := Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  have hQ := multigraph_quotient_agl hk ht hμ a b c e
  have hy_ord : orderOf y = (p ^ k - 1) * t := hQ.2.2.2.2.mp hcard
  obtain ⟨eAff⟩ := hQ.2.1
  have hP := prop_Schur_ne_two_four hk ht y hy_ord hQ.1 eAff (by omega) (by omega)
  let φ : Group.Abelianization G ≃* Subgroup.zpowers y :=
    abelianizationMulEquivZPowers hk ht y hy_ord hQ.1 eAff (by omega) (by omega)
  set xb : Group.Abelianization G := Group.Abelianization.of x
  set yb : Group.Abelianization G := Group.Abelianization.of y
  set yqb : Group.Abelianization G := Group.Abelianization.of yq
  have hyb_ord : orderOf yb = (p ^ k - 1) * t :=
    orderOf_abelianization_of_y hk ht y hy_ord hQ.1 eAff (by omega) (by omega)
  have hyb_zpow_iff : ∀ m : ℤ, yb ^ m = 1 ↔ (((p ^ k - 1) * t : ℕ) : ℤ) ∣ m := fun m ↦ by
    rw [← orderOf_dvd_iff_zpow_eq_one, hyb_ord]
  have hyb_1q_iff : ∀ w : ℤ, yb ^ ((1 - (p ^ k : ℤ)) * w) = 1 ↔ (w : ZMod t) = 0 := fun w ↦
    (hyb_zpow_iff _).trans (zmod_mul_q_sub_one_eq_zero_iff (by omega) w)
  have hxyb_sq : (xb * yb) ^ 2 = 1 := by
    rw [← map_mul, ← map_pow, multigraph_rel_xy_sq, map_one]
  have he_zero : ∀ i : ℕ, 1 ≤ i → i ≤ k - 1 → (e i : ZMod t) = 0 := fun i hi1 hik ↦ by
    have hrel := congrArg Group.Abelianization.of (multigraph_rel_comm_trans p k t μ a b c e hi1
      hik)
    rw [map_mul, map_rcomm, (rcomm_eq_one_iff_commute _ _).mpr (Commute.all _ _), one_mul,
      map_zpow, map_one] at hrel
    exact (hyb_1q_iff (e i)).mp hrel
  have hrel_a : xb ^ expectedFaceLen (p ^ k) * yb ^ ((1 - (p ^ k : ℤ)) * a) = 1 := by
    simpa [xb, yb] using congrArg Group.Abelianization.of (multigraph_rel_x_pow p k t μ a b c e)
  have hrel_b : (xb * yb * yqb) ^ p * yb ^ ((1 - (p ^ k : ℤ)) * b) = 1 := by
    have h := congrArg Group.Abelianization.of (multigraph_rel_trans_pow p k t μ a b c e)
    rw [map_mul, map_pow, map_mul, map_mul, map_zpow, map_one] at h; exact h
  have hrel_c : (xb * yb * yqb) ^ coeffLiftSum k μ * yb ^ ((1 - (p ^ k : ℤ)) * c) = 1 := by
    have h := congrArg Group.Abelianization.of (multigraph_rel_W p k t μ a b c e)
    rw [map_mul, map_zpow, abel_fgW, map_one, map_mul, map_mul] at h; exact h
  have hxyb_pow : ∃ m : ℕ, m < (p ^ k - 1) * t ∧ xb * yb = yb ^ m := by
    obtain ⟨k0, hk0⟩ := Subgroup.mem_zpowers_iff.mp (φ (xb * yb)).2
    have hpos : 0 < (p ^ k - 1) * t := Nat.mul_pos (by omega) (by omega)
    let m : ℕ := (k0 % (((p ^ k - 1) * t : ℕ) : ℤ)).toNat
    have hmZ : (m : ℤ) = k0 % (((p ^ k - 1) * t : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k0 (by omega))
    refine ⟨m, Int.ofNat_lt.mp (hmZ ▸ Int.emod_lt_of_pos k0 (by omega)),
      φ.injective (Subtype.ext ?_)⟩
    rw [map_pow, abelianizationMulEquivZPowers_of_y, Subgroup.coe_pow]
    change (φ (xb * yb) : G) = y ^ m
    rw [← hk0, ← zpow_natCast, hmZ, ← hy_ord, zpow_mod_orderOf]
  rw [isAdmissibleMultigraphParams_iff]; refine ⟨ht, he_zero, ?_⟩
  by_cases hev : Even (p ^ k)
  · simp only [hev, ↓reduceIte]
    have hp2 : p = 2 := prime_eq_two_of_even_pow hev
    have hyqb1 : yqb = 1 := by simp [yqb, yq, hev]
    have hb0 : (b : ZMod t) = 0 := by
      have hp_sq : (xb * yb) ^ p = 1 := (congrArg ((xb * yb) ^ ·) hp2).trans hxyb_sq
      rw [hyqb1, mul_one, hp_sq, one_mul] at hrel_b; exact (hyb_1q_iff b).mp hrel_b
    have hq1_odd : Odd (p ^ k - 1) := by obtain ⟨u, hu⟩ := hev; exact ⟨u - 1, by omega⟩
    have hxy_S : (xb * yb) ^ coeffLiftSum k μ = xb * yb :=
      pow_odd_eq_self_of_sq_eq_one hxyb_sq (odd_coeffLiftSum_of_even_primePow hq hev hμ)
    have hxy_q1 : (xb * yb) ^ (p ^ k - 1) = xb * yb := pow_odd_eq_self_of_sq_eq_one hxyb_sq hq1_odd
    have hrel_a' : (xb * yb) * yb ^ ((1 - (p ^ k : ℤ)) * (a + 1)) = 1 := by
      rw [expectedFaceLen_of_even hev (by omega)] at hrel_a
      have h1 : xb ^ (p ^ k - 1) = (xb * yb) ^ (p ^ k - 1) * yb ^ (1 - (p ^ k : ℤ)) := by
        rw [mul_pow, mul_assoc, ← zpow_natCast yb (p ^ k - 1), ← zpow_add,
          show ((p ^ k - 1 : ℕ) : ℤ) + (1 - (p ^ k : ℤ)) = 0 by
            zify [show 1 ≤ p ^ k by omega]; ring,
          zpow_zero, mul_one]
      rw [h1, hxy_q1, mul_assoc, ← zpow_add,
        show (1 - (p ^ k : ℤ)) + (1 - (p ^ k : ℤ)) * a = (1 - (p ^ k : ℤ)) * (a + 1) by ring]
        at hrel_a
      exact hrel_a
    have hrel_c' : (xb * yb) * yb ^ ((1 - (p ^ k : ℤ)) * c) = 1 := by
      rwa [hyqb1, mul_one, hxy_S] at hrel_c
    refine ⟨hb0, ?_⟩
    by_cases hxy1 : xb * yb = 1
    · left; rw [hxy1, one_mul] at hrel_a' hrel_c'
      have ha1 : ((a + 1 : ℤ) : ZMod t) = 0 := (hyb_1q_iff (a + 1)).mp hrel_a'
      push_cast at ha1; exact ⟨eq_neg_of_add_eq_zero_left ha1, (hyb_1q_iff c).mp hrel_c'⟩
    · right
      obtain ⟨m, hm_lt, hxy_m⟩ := hxyb_pow
      have h2m_eq : 2 * m = (p ^ k - 1) * t :=
        two_mul_eq_orderOf_of_involution hyb_ord hxyb_sq hxy1 hm_lt hxy_m
      have ht_ev : Even t := even_iff_two_dvd.mpr
        ((Nat.coprime_two_left.mpr hq1_odd).dvd_of_dvd_mul_left ⟨m, h2m_eq.symm⟩)
      obtain ⟨s, hs⟩ := ht_ev
      have hm_eq : m = (p ^ k - 1) * s := by
        have h2s : 2 * m = 2 * ((p ^ k - 1) * s) := by rw [h2m_eq, hs]; ring
        omega
      have hxy_s : xb * yb = yb ^ (-((1 - (p ^ k : ℤ)) * (s : ℤ))) := by
        rw [hxy_m, hm_eq, ← zpow_natCast]; congr 1; zify [show 1 ≤ p ^ k by omega]; ring
      rw [hxy_s, ← zpow_add,
        show -((1 - (p ^ k : ℤ)) * (s : ℤ)) + (1 - (p ^ k : ℤ)) * (a + 1) =
          (1 - (p ^ k : ℤ)) * (a + 1 - (s : ℤ)) by ring] at hrel_a'
      rw [hxy_s, ← zpow_add,
        show -((1 - (p ^ k : ℤ)) * (s : ℤ)) + (1 - (p ^ k : ℤ)) * c =
          (1 - (p ^ k : ℤ)) * (c - (s : ℤ)) by ring] at hrel_c'
      have ha_s : ((a + 1 - (s : ℤ) : ℤ) : ZMod t) = 0 := (hyb_1q_iff _).mp hrel_a'
      have hc_s : ((c - (s : ℤ) : ℤ) : ZMod t) = 0 := (hyb_1q_iff _).mp hrel_c'
      push_cast at ha_s hc_s
      exact ⟨⟨s, hs⟩, by rw [show t / 2 = s by omega]; linear_combination ha_s,
        by rw [show t / 2 = s by omega]; exact sub_eq_zero.mp hc_s⟩
  · simp only [hev, ↓reduceIte]
    have hp_odd : Odd p := odd_prime_of_not_even_pow hk hev
    have hq_odd : Odd (p ^ k) := Nat.not_even_iff_odd.mp hev
    have hyqb_eq : yqb = yb ^ ((p ^ k - 1) / 2) := by
      dsimp only [yqb, yq, yb]; simp only [hev, ↓reduceIte, map_pow]
    have hxy_ne1 : xb * yb ≠ 1 := fun h1 ↦ by
      have hxy_comm : x * y ∈ commutator G := by
        rw [← Group.Abelianization.ker_of G, MonoidHom.mem_ker, map_mul]; exact h1
      have hxy_ord_dvd_q : orderOf (x * y) ∣ p ^ k := by
        have h := orderOf_dvd_natCard (⟨x * y, hxy_comm⟩ : commutator G)
        rwa [Subgroup.orderOf_mk, hP.2.2.2.2.1] at h
      have hcop : Nat.Coprime 2 (p ^ k) := Nat.coprime_two_left.mpr hq_odd
      have hxy1 : x * y = 1 := orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (multigraph_rel_xy_sq p k t μ a b c e))
          hxy_ord_dvd_q))
      exact multigraph_xy_ne_one hq hμ hxy1
    have h2_half : 2 * ((p ^ k - 1) / 2) = p ^ k - 1 := by obtain ⟨u, hu⟩ := hq_odd; omega
    have hxy_inv : xb * yb = yb ^ (((p ^ k - 1) / 2) * t) := by
      obtain ⟨m, hm_lt, hxy_m⟩ := hxyb_pow
      have h2m_eq := two_mul_eq_orderOf_of_involution hyb_ord hxyb_sq hxy_ne1 hm_lt hxy_m
      have hm_eq : m = ((p ^ k - 1) / 2) * t := by
        have h2 : 2 * m = 2 * (((p ^ k - 1) / 2) * t) := by rw [h2m_eq, ← mul_assoc, h2_half]
        omega
      rw [hxy_m, hm_eq]
    have hyb_half_iff : ∀ w : ℤ,
        yb ^ ((((p ^ k - 1) / 2 : ℕ) : ℤ) * w) = 1 ↔ ((2 * t : ℕ) : ℤ) ∣ w := fun w ↦ by
      rw [hyb_zpow_iff]
      have hmul : (((p ^ k - 1) * t : ℕ) : ℤ) =
          (((p ^ k - 1) / 2 : ℕ) : ℤ) * ((2 * t : ℕ) : ℤ) := by
        have h1 : (p ^ k - 1) * t = ((p ^ k - 1) / 2) * (2 * t) := by
          calc (p ^ k - 1) * t = 2 * ((p ^ k - 1) / 2) * t := by rw [h2_half]
            _ = ((p ^ k - 1) / 2) * (2 * t) := by ring
        exact_mod_cast h1
      rw [hmul]; exact mul_dvd_mul_iff_left (by omega : (((p ^ k - 1) / 2 : ℕ) : ℤ) ≠ 0)
    have hqZ : (1 - (p ^ k : ℤ)) = -2 * (((p ^ k - 1) / 2 : ℕ) : ℤ) := by
      have h1 : ((p ^ k - 1 : ℕ) : ℤ) = 2 * (((p ^ k - 1) / 2 : ℕ) : ℤ) := by
        exact_mod_cast h2_half.symm
      have h2 : ((p ^ k - 1 : ℕ) : ℤ) = (p ^ k : ℤ) - 1 := by zify [show 1 ≤ p ^ k by omega]
      linarith
    have hb_dvd : ((2 * t : ℕ) : ℤ) ∣ (t : ℤ) + (p : ℤ) - 2 * b := by
      rw [mul_pow, pow_odd_eq_self_of_sq_eq_one hxyb_sq hp_odd, hyqb_eq, ← pow_mul, hxy_inv,
        ← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add] at hrel_b
      rw [show ((((p ^ k - 1) / 2 * t : ℕ) : ℤ) + (((p ^ k - 1) / 2 * p : ℕ) : ℤ) +
          (1 - (p ^ k : ℤ)) * b) =
          (((p ^ k - 1) / 2 : ℕ) : ℤ) * ((t : ℤ) + (p : ℤ) - 2 * b) by
        rw [hqZ]; push_cast; ring] at hrel_b
      exact (hyb_half_iff _).mp hrel_b
    have ht_odd : Odd t := by
      obtain ⟨r, hr⟩ := hb_dvd; obtain ⟨u, hu⟩ := hp_odd; rw [Nat.odd_iff]
      have h2dvd : (2 : ℤ) ∣ (t : ℤ) + (p : ℤ) := ⟨(t : ℤ) * r + b, by push_cast at hr; linarith⟩
      omega
    have hb_eq : (b : ZMod t) = (((p + t) / 2 : ℕ) : ZMod t) := by
      obtain ⟨r, hr⟩ := hb_dvd; obtain ⟨m, rfl⟩ := ht_odd; obtain ⟨u, hu⟩ := hp_odd
      rw [show (p + (2 * m + 1)) / 2 = u + m + 1 by omega, ← sub_eq_zero, ← Int.cast_natCast,
        ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨-r, ?_⟩
      have hpZ : (p : ℤ) = 2 * (u : ℤ) + 1 := by exact_mod_cast hu
      push_cast at hr ⊢; linarith
    have ha_eq : (a : ZMod t) =
        if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ZMod t) else -1 := by
      have hmod4 : p ^ k % 4 = 1 ∨ p ^ k % 4 = 3 := by obtain ⟨u, hu⟩ := hq_odd; omega
      rcases hmod4 with h1 | h3
      · simp only [show p ^ k % 4 ≠ 3 by omega, ↓reduceIte]
        rw [expectedFaceLen_of_mod_four_eq_one h1] at hrel_a
        have hxy_q1 : (xb * yb) ^ (p ^ k - 1) = 1 := by
          rw [← h2_half, pow_mul, hxyb_sq, one_pow]
        have hx_q1 : xb ^ (p ^ k - 1) = yb ^ (1 - (p ^ k : ℤ)) := by
          have h := mul_pow xb yb (p ^ k - 1); rw [hxy_q1] at h
          calc xb ^ (p ^ k - 1)
              = (xb ^ (p ^ k - 1) * yb ^ (p ^ k - 1)) * yb ^ (1 - (p ^ k : ℤ)) := by
                  rw [mul_assoc, ← zpow_natCast yb (p ^ k - 1), ← zpow_add,
                    show ((p ^ k - 1 : ℕ) : ℤ) + (1 - (p ^ k : ℤ)) = 0 by
                      zify [show 1 ≤ p ^ k by omega]; ring, zpow_zero, mul_one]
            _ = yb ^ (1 - (p ^ k : ℤ)) := by rw [← h, one_mul]
        rw [hx_q1, ← zpow_add,
          show (1 - (p ^ k : ℤ)) + (1 - (p ^ k : ℤ)) * a = (1 - (p ^ k : ℤ)) * (a + 1) by ring]
          at hrel_a
        have ha1 : ((a + 1 : ℤ) : ZMod t) = 0 := (hyb_1q_iff (a + 1)).mp hrel_a
        push_cast at ha1; exact eq_neg_of_add_eq_zero_left ha1
      · simp only [h3, ↓reduceIte]
        rw [expectedFaceLen_of_mod_four_eq_three h3 (by omega)] at hrel_a
        have hxy_half : (xb * yb) ^ ((p ^ k - 1) / 2) = xb * yb :=
          pow_odd_eq_self_of_sq_eq_one hxyb_sq (Nat.odd_iff.mpr (by omega))
        have hx_half : xb ^ ((p ^ k - 1) / 2) =
            (xb * yb) * yb ^ (-(((p ^ k - 1) / 2 : ℕ) : ℤ)) := by
          rw [← hxy_half, mul_pow, mul_assoc, ← zpow_natCast yb _, ← zpow_add, add_neg_cancel,
            zpow_zero, mul_one]
        rw [hx_half, hxy_inv, mul_assoc, ← zpow_natCast, ← zpow_add, ← zpow_add] at hrel_a
        rw [show ((((p ^ k - 1) / 2 * t : ℕ) : ℤ) +
            (-(((p ^ k - 1) / 2 : ℕ) : ℤ) + (1 - (p ^ k : ℤ)) * a)) =
            (((p ^ k - 1) / 2 : ℕ) : ℤ) * ((t : ℤ) - 1 - 2 * a) by
          rw [hqZ]; push_cast; ring] at hrel_a
        obtain ⟨r, hr⟩ := (hyb_half_iff _).mp hrel_a; obtain ⟨m, rfl⟩ := ht_odd
        rw [show (2 * m + 1 - 1) / 2 = m by omega, ← sub_eq_zero, ← Int.cast_natCast,
          ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨-r, by push_cast at hr ⊢; linarith⟩
    have hc_eq : (c : ZMod t) = (coeffLiftSum k μ : ZMod t) * (((t + 1) / 2 : ℕ) : ZMod t) := by
      have htrans_b : xb * yb * yqb = yb ^ (((p ^ k - 1) / 2) * (t + 1)) := by
        rw [hxy_inv, hyqb_eq, ← pow_add, mul_add, mul_one]
      rw [htrans_b, ← pow_mul, ← zpow_natCast, ← zpow_add] at hrel_c
      rw [show (((((p ^ k - 1) / 2) * (t + 1) * coeffLiftSum k μ : ℕ) : ℤ) +
          (1 - (p ^ k : ℤ)) * c) =
          (((p ^ k - 1) / 2 : ℕ) : ℤ) * (((t + 1 : ℕ) : ℤ) * (coeffLiftSum k μ : ℤ) - 2 * c) by
        rw [hqZ]; push_cast; ring] at hrel_c
      obtain ⟨r, hr⟩ := (hyb_half_iff _).mp hrel_c; obtain ⟨m, rfl⟩ := ht_odd
      rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, ← sub_eq_zero, ← Nat.cast_mul,
        ← Int.cast_natCast, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨-r, by push_cast at hr ⊢; linarith⟩
    exact ⟨ht_odd, ha_eq, hb_eq, hc_eq⟩

/-- **Theorem 3 (Converse direction, repaired for odd $q$)**:
if $q = p^k > 4$, $\mu$ is monic primitive, and `(p, k, t, μ, a, b, c, e)` satisfies
`IsAdmissibleMultigraphParams`, then `PresentedGroup (multigraphRelators p k t μ a b c e)` has
order $q(q - 1)t$ and generator `of 1` has order $(q - 1)t$. -/
theorem thm_Gpt_converse {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    Nat.card (PresentedGroup (multigraphRelators p k t μ a b c e)) = p ^ k * (p ^ k - 1) * t ∧
      orderOf (PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t μ a b c e)) =
        (p ^ k - 1) * t := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  have hcard : Nat.card (PresentedGroup (multigraphRelators p k t
      (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)) = p ^ k * (p ^ k - 1) * t := by
    rw [Nat.card_congr (multigraphPresentedMulEquivModel hq hξ hadm).toEquiv,
      card_multigraphModelGroup hk hadm.one_le ξ hξ]
  have : (Subgroup.zpowers
      ((PresentedGroup.of 1 : PresentedGroup (multigraphRelators p k t
        (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a b c e)
  exact ⟨hcard, (multigraph_quotient_agl hk hadm.one_le hμ a b c e).2.2.2.2.mp hcard⟩

private lemma zmod5_three_two_mul : (3 : ZMod 5) * 2 = 1 := by decide
private lemma zmod5_two_three_mul : (2 : ZMod 5) * 3 = 1 := by decide
private lemma zmod5_three_add_two : (3 : ZMod 5) + 2 = 0 := by decide
private lemma erratum_alpha8_eval :
    (if Even (3 % 5) then 3 % 5 else 3 % 5 + 5) = 8 := by decide

private lemma zmod5_unit3_orderOf :
    orderOf (⟨3, 2, zmod5_three_two_mul, zmod5_two_three_mul⟩ : (ZMod 5)ˣ) = 4 := by
  rw [orderOf_eq_iff (by decide : 0 < 4)]
  refine ⟨Units.ext (by decide), fun m hm4 hm0 hpow ↦ ?_⟩
  have hv := congrArg (fun u : (ZMod 5)ˣ ↦ (u : ZMod 5)) hpow
  interval_cases m <;> exact absurd hv (by decide)

/-- **Erratum 2 counterexample (`\label{thm:Gpt}` for odd $q$)**:
for $p = 5$, $k = 1$ ($q = 5 > 4$), $t = 3$, and the monic primitive polynomial
$\mu(X) = X + 2 \in \mathbb{F}_5[X]$:
- `coeffLiftSum 1 (X + 2) = 3` and `alphaEvenLift 5 1 (X + 2) = 8`, so the paper's literal
  formula gives $c_{\mathrm{paper}} = \alpha(\mu)/2 = 4 \equiv 1 \pmod 3$;
- with $a = -1$, $b = (5 + 3)/2 = 4$, $e = 0$, and $c_{\mathrm{paper}} = 4$, the presented group
  has order $\ne 5 \cdot 4 \cdot 3 = 60$ (in fact $\le 20$);
- with $c_{\mathrm{true}} = 0$, the presented group has the full order $60$, yet
  $(0 : \mathbb{Z}/3\mathbb{Z}) \ne (4 : \mathbb{Z}/3\mathbb{Z})$. -/
theorem erratum_thm_Gpt_odd_c :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let μ : Polynomial (ZMod 5) := Polynomial.X + Polynomial.C 2
    IsMonicPrimitivePoly 5 1 μ ∧
    coeffLiftSum 1 μ = 3 ∧
    alphaEvenLift 5 1 μ = 8 ∧
    Nat.card (PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))) ≤ 20 ∧
    Nat.card (PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))) ≠ 5 * (5 - 1) * 3 ∧
    Nat.card (PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 0 (fun _ ↦ 0))) = 5 * (5 - 1) * 3 ∧
    ((0 : ℤ) : ZMod 3) ≠ ((alphaEvenLift 5 1 μ / 2 : ℕ) : ZMod 3) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let μ : Polynomial (ZMod 5) := Polynomial.X + Polynomial.C 2
  let u3 : (ZMod 5)ˣ := ⟨3, 2, zmod5_three_two_mul, zmod5_two_three_mul⟩
  let e5 : GaloisField 5 1 ≃+* ZMod 5 := GaloisField.equivZmodP 5
  let ξ : (GaloisField 5 1)ˣ := Units.map e5.symm.toMonoidHom u3
  have hord3 : orderOf u3 = 4 := zmod5_unit3_orderOf
  have hξ : orderOf ξ = 5 ^ 1 - 1 := by
    change orderOf (Units.mapEquiv e5.symm.toMulEquiv u3) = 4
    rw [MulEquiv.orderOf_eq, hord3]
  have hmin : minpoly (ZMod 5) (ξ : GaloisField 5 1) = μ := by
    have hroot : Polynomial.aeval (ξ : GaloisField 5 1) μ = 0 := by
      apply e5.injective
      have hξ_val : e5 (ξ : GaloisField 5 1) = (3 : ZMod 5) := e5.apply_symm_apply 3
      simp only [μ, map_add, Polynomial.aeval_X, Polynomial.aeval_C, map_zero, hξ_val]
      have hC : e5 (algebraMap (ZMod 5) (GaloisField 5 1) 2) = (2 : ZMod 5) := by
        rw [show (2 : ZMod 5) = ((2 : ℕ) : ZMod 5) from rfl, map_natCast, map_natCast]
      rw [hC]; exact zmod5_three_add_two
    exact (minpoly.eq_of_irreducible_of_monic
      (Polynomial.irreducible_of_degree_eq_one (Polynomial.degree_X_add_C 2)) hroot
      (Polynomial.monic_X_add_C 2)).symm
  have hμ : IsMonicPrimitivePoly 5 1 μ := hmin ▸ isMonicPrimitivePoly_minpoly le_rfl hξ
  have hS : coeffLiftSum 1 μ = 3 := by
    rw [coeffLiftSum_def, Finset.sum_range_one, show μ.coeff 0 = (2 : ZMod 5) by simp [μ]]; rfl
  have halpha : alphaEvenLift 5 1 μ = 8 := by
    rw [alphaEvenLift_def, hS]; exact erratum_alpha8_eval
  have hadm0 : IsAdmissibleMultigraphParams 5 1 3 μ (-1) 4 0 (fun _ ↦ 0) := by
    rw [isAdmissibleMultigraphParams_iff]
    refine ⟨by decide, fun i hi1 hik ↦ by omega, ?_⟩
    simp only [show ¬ Even (5 ^ 1) by decide, ↓reduceIte, hS]
    exact ⟨by decide, by decide, by decide, by decide⟩
  have hcard0 : Nat.card (PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 0 (fun _ ↦ 0))) =
      5 * (5 - 1) * 3 := by
    simpa using (thm_Gpt_converse (p := 5) (k := 1) (t := 3) (by decide) hμ hadm0).1
  have hcard4_le : Nat.card (PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))) ≤
      20 := by
    set G := PresentedGroup (multigraphRelators 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))
    set y : G := PresentedGroup.of 1; set N : Subgroup G := Subgroup.zpowers (y ^ (5 ^ 1 - 1))
    have : N.Normal :=
      Subgroup.normal_of_le_center (multigraph_zpowers_le_center 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))
    have hQ := multigraph_quotient_agl (p := 5) (k := 1) (t := 3) le_rfl (by decide) hμ (-1) 4 4
      (fun _ ↦ 0)
    have _ : Finite G := hQ.2.2.1; obtain ⟨eAff⟩ := hQ.2.1
    have hcard_Q : Nat.card (G ⧸ N) = 20 := by
      rw [Nat.card_congr eAff.toEquiv, TauCeti.card_affineGroup, GaloisField.card 5 1 one_ne_zero]
      decide
    have hcard_G : Nat.card G = 20 * Nat.card N := by
      have h := Subgroup.card_eq_card_quotient_mul_card_subgroup N; rwa [hcard_Q] at h
    have hN_dvd : Nat.card N ∣ 3 := by
      rw [Nat.card_zpowers]
      exact orderOf_dvd_of_pow_eq_one
        (by rw [← pow_mul]; exact multigraph_rel_y_pow 5 1 3 μ (-1) 4 4 (fun _ ↦ 0))
    rcases Nat.prime_three.eq_one_or_self_of_dvd (Nat.card N) hN_dvd with hN1 | hN3
    · rw [hcard_G, hN1, mul_one]
    · exfalso
      have hcard60 : Nat.card G = 5 ^ 1 * (5 ^ 1 - 1) * 3 := by rw [hcard_G, hN3]; decide
      have hadm4 := thm_Gpt_forward (p := 5) (k := 1) (t := 3) (by decide) (by decide) hμ hcard60
      rw [isAdmissibleMultigraphParams_iff] at hadm4
      have hc4 := hadm4.2.2; simp only [show ¬ Even (5 ^ 1) by decide, ↓reduceIte, hS] at hc4
      exact absurd hc4.2.2.2 (by decide)
  exact ⟨hμ, hS, halpha, hcard4_le,
    fun heq ↦ by rw [heq] at hcard4_le; exact absurd hcard4_le (by decide),
    hcard0, by rw [halpha]; decide⟩

end TheoremThree

/-! ### Section 5: Canonical Maps `M₀`, `M₁`, `M₂` on `PaperLib.RibbonGraph` and Table 1 -/

section CanonicalMapsAndTable1

/-- Canonical Cayley map on `PresentedGroup (multigraphRelators p k t μ a b c e)` for admissible
parameters `(p, k, t, μ, a, b, c, e)` with `p ^ k > 4`. -/
noncomputable def multigraphCayleyMap {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) : PaperLib.RibbonGraph.{0} :=
  let G := PresentedGroup (multigraphRelators p k t μ a b c e)
  have : (Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  let _ : Finite G :=
    (multigraph_quotient_agl (one_le_k_of_four_lt hq) hadm.one_le hμ a b c e).2.2.1
  let _ : Fintype G := Fintype.ofFinite G; let _ : DecidableEq G := Classical.decEq G
  RibbonGraph.cayleyMap (PresentedGroup.of 1 : G)
    ((PresentedGroup.of 0 : G) * PresentedGroup.of 1)
    (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e)

/-- `multigraphCayleyMap` is an orientably-regular embedding of $K_{p^k}^{(t)}$. -/
theorem isOrientablyRegularCompleteMultigraph_multigraphCayleyMap {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ)
    {a b c : ℤ} {e : ℕ → ℤ} (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    IsOrientablyRegularCompleteMultigraph (multigraphCayleyMap hq hμ hadm) (p ^ k) t := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set G := PresentedGroup
    (multigraphRelators p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)
  have : (Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a b c e)
  let _ : Finite G := (multigraph_quotient_agl hk hadm.one_le hμ a b c e).2.2.1
  let _ : Fintype G := Fintype.ofFinite G; let _ : DecidableEq G := Classical.decEq G
  let _ : Fintype (TauCeti.AffineGroup (GaloisField p k)) := Fintype.ofFinite _
  let _ : DecidableEq (TauCeti.AffineGroup (GaloisField p k)) := Classical.decEq _
  set y : G := PresentedGroup.of 1; set z : G := PresentedGroup.of 0 * PresentedGroup.of 1
  set N : Subgroup G := Subgroup.zpowers (y ^ (p ^ k - 1))
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) _ a b c e).trans (simplePresEquivAffine hk hξ)
  let π : G →* TauCeti.AffineGroup (GaloisField p k) := eQ.toMonoidHom.comp (QuotientGroup.mk' N)
  have hπ_ker : π.ker = N := by ext g; simp [π]
  have hπ_y : π y = affineV ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e (QuotientGroup.mk (PresentedGroup.of 1))) =
      _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_one]
  have hπ_z : π z = affineU ξ * affineV ξ := by
    change simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e
        (QuotientGroup.mk (PresentedGroup.of 0 * PresentedGroup.of 1))) = _
    rw [QuotientGroup.mk_mul, map_mul, multigraphQuotientSimpleEquiv_mk_of,
      multigraphQuotientSimpleEquiv_mk_of, map_mul, simplePresEquivAffine_of_zero,
      simplePresEquivAffine_of_one]
  obtain ⟨hcard, hord⟩ := thm_Gpt_converse hq hμ hadm
  have hQ_map : IsOrientablyRegularCompleteMultigraph
      (RibbonGraph.cayleyMap (π y) (π z)
        (by rw [hπ_z]; exact affineU_mul_affineV_ne_one ξ)
        (by rw [hπ_z]; exact affineU_mul_affineV_sq ξ)) (p ^ k) 1 := by
    have hbase := isOrientablyRegularCompleteMultigraph_simpleCompleteMap hk hξ
    change IsOrientablyRegularCompleteMultigraph
      (@RibbonGraph.cayleyMap (TauCeti.AffineGroup (GaloisField p k)) _
        (Fintype.ofFinite _) (Classical.decEq _)
        (affineV ξ) (affineU ξ * affineV ξ)
        (affineU_mul_affineV_ne_one ξ) (affineU_mul_affineV_sq ξ)) (p ^ k) 1 at hbase
    simp only [hπ_y, hπ_z]; exact hbase
  exact isOrientablyRegularCompleteMultigraph_cayleyMap_of_quotientHom
    (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t _ a b c e)
    (multigraph_closure_y_z_eq_top p k t _ a b c e) (by omega) hadm.one_le hcard hord π hπ_ker
    (by rw [hπ_z]; exact affineU_mul_affineV_ne_one ξ)
    (by rw [hπ_z]; exact affineU_mul_affineV_sq ξ) hQ_map

private lemma orderOf_zpow_eq_natAbs {G : Type*} [Group G] (g : G) (a : ℤ) :
    orderOf (g ^ a) = orderOf (g ^ a.natAbs) := by
  rcases Int.natAbs_eq a with h | h
  · rw [h, Int.natAbs_natCast, zpow_natCast]
  · rw [h, zpow_neg, zpow_natCast, orderOf_inv, Int.natAbs_neg, Int.natAbs_natCast]

private lemma orderOf_faceGen_multigraph {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    orderOf (PresentedGroup.of 0 : PresentedGroup (multigraphRelators p k t μ a b c e)) =
      expectedFaceLen (p ^ k) * (t / Nat.gcd a.natAbs t) := by
  have hk : 1 ≤ k := one_le_k_of_four_lt hq
  obtain ⟨ξ, hξ, rfl⟩ := (isMonicPrimitivePoly_iff_exists_primitive hk).mp hμ
  set G := PresentedGroup
    (multigraphRelators p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e)
  set x : G := PresentedGroup.of 0; set y : G := PresentedGroup.of 1
  set N : Subgroup G := Subgroup.zpowers (y ^ (p ^ k - 1))
  have : N.Normal := Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t _ a b c e)
  have _ : Finite G := (multigraph_quotient_agl hk hadm.one_le hμ a b c e).2.2.1
  let eQ : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k) :=
    (multigraphQuotientSimpleEquiv (t := t) _ a b c e).trans (simplePresEquivAffine hk hξ)
  have hord_qx : orderOf (QuotientGroup.mk x : G ⧸ N) = expectedFaceLen (p ^ k) := by
    rw [← eQ.orderOf_eq]
    change orderOf (simplePresEquivAffine hk hξ
      (multigraphQuotientSimpleEquiv (t := t) _ a b c e
        (QuotientGroup.mk (PresentedGroup.of 0)))) = _
    rw [multigraphQuotientSimpleEquiv_mk_of, simplePresEquivAffine_of_zero, orderOf_affineU hξ]
  have hell_pos : 0 < expectedFaceLen (p ^ k) := by
    have _ : Finite (G ⧸ N) := Finite.of_equiv _ eQ.symm.toEquiv
    rw [← hord_qx]; exact orderOf_pos _
  obtain ⟨_, hy_ord⟩ := thm_Gpt_converse hq hμ hadm
  have hord_yq1 : orderOf (y ^ (p ^ k - 1)) = t := by
    rw [orderOf_pow' y (by omega), hy_ord, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ (by omega)]
  have hx_ell : x ^ expectedFaceLen (p ^ k) = (y ^ (p ^ k - 1)) ^ a := by
    have h := multigraph_rel_x_pow p k t (minpoly (ZMod p) (ξ : GaloisField p k)) a b c e
    have hinv : y ^ ((1 - (p ^ k : ℤ)) * a) = ((y ^ (p ^ k - 1)) ^ a)⁻¹ := by
      rw [← zpow_neg, ← zpow_natCast y (p ^ k - 1), ← zpow_mul]
      congr 1; zify [show 1 ≤ p ^ k by omega]; ring
    rw [hinv] at h; exact eq_of_mul_inv_eq_one h
  have hord_x_ell : orderOf (x ^ expectedFaceLen (p ^ k)) = t / Nat.gcd a.natAbs t := by
    rw [hx_ell, orderOf_zpow_eq_natAbs, orderOf_pow (n := a.natAbs), hord_yq1, Nat.gcd_comm]
  obtain ⟨s, hs⟩ : expectedFaceLen (p ^ k) ∣ orderOf x := by
    rw [← hord_qx]
    exact orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, pow_orderOf_eq_one]; rfl)
  have hord_pow : orderOf (x ^ expectedFaceLen (p ^ k)) = s := by
    rw [orderOf_pow' x hell_pos.ne', hs, Nat.gcd_eq_right (dvd_mul_right _ _),
      Nat.mul_div_cancel_left _ hell_pos]
  rw [hs, ← hord_pow, hord_x_ell]

private lemma schlafliType_and_genus_multigraphCayleyMap {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    let M := multigraphCayleyMap hq hμ hadm
    let m := expectedFaceLen (p ^ k) * (t / Nat.gcd a.natAbs t)
    SchlafliType M m ((p ^ k - 1) * t) ∧
    M.faceCount * m = p ^ k * (p ^ k - 1) * t ∧
    2 - 2 * (M.genus : ℤ) = (p ^ k : ℤ) - (p ^ k * (p ^ k - 1) * t / 2 : ℕ) + M.faceCount := by
  intro M m
  have hM := isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  have : (Subgroup.zpowers ((PresentedGroup.of 1 : G) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  let _ : Finite G :=
    (multigraph_quotient_agl (one_le_k_of_four_lt hq) hadm.one_le hμ a b c e).2.2.1
  let _ : Fintype G := Fintype.ofFinite G; let _ : DecidableEq G := Classical.decEq G
  have hgen := multigraph_closure_y_z_eq_top p k t μ a b c e
  have hord_x := orderOf_faceGen_multigraph hq hμ hadm
  obtain ⟨hcard, hord_y⟩ := thm_Gpt_converse hq hμ hadm
  have hsch : SchlafliType M m ((p ^ k - 1) * t) := by
    dsimp only [M, multigraphCayleyMap]
    let eAut := RibbonGraph.autMulEquivCayleyMap (PresentedGroup.of 1 : G)
      (PresentedGroup.of 0 * PresentedGroup.of 1)
      (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e) hgen
    have hS := schlafliType_of_isRegular
      (RibbonGraph.isRegular_cayleyMap (PresentedGroup.of 1 : G)
        (PresentedGroup.of 0 * PresentedGroup.of 1)
        (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e) hgen) (1 : G)
    rw [← eAut.orderOf_eq, RibbonGraph.autMulEquivCayleyMap_faceGen, mul_inv_cancel_right, hord_x,
      ← eAut.orderOf_eq, RibbonGraph.autMulEquivCayleyMap_vertexGen, hord_y] at hS
    exact hS
  have hFmul : M.faceCount * m = p ^ k * (p ^ k - 1) * t := by
    have hF := RibbonGraph.faceCount_cayleyMap_mul_orderOf (PresentedGroup.of 1 : G)
      (PresentedGroup.of 0 * PresentedGroup.of 1)
      (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e)
    rw [mul_inv_cancel_right, hord_x, ← Nat.card_eq_fintype_card, hcard] at hF; exact hF
  have hχ := hM.1.isConnected.two_sub_two_mul_genus
  rw [RibbonGraph.eulerChar_def, hM.2.1, edgeCount_eq_of_completeMultigraph hM.2] at hχ
  exact ⟨hsch, hFmul, hχ⟩

private lemma finite_presentedGroup_multigraph {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (ht : 1 ≤ t) : Finite (PresentedGroup (multigraphRelators p k t μ a b c e)) := by
  have : (Subgroup.zpowers ((PresentedGroup.of 1 :
      PresentedGroup (multigraphRelators p k t μ a b c e)) ^ (p ^ k - 1))).Normal :=
    Subgroup.normal_of_le_center (multigraph_zpowers_le_center p k t μ a b c e)
  exact (multigraph_quotient_agl (one_le_k_of_four_lt hq) ht hμ a b c e).2.2.1

/-- Automorphism group of `multigraphCayleyMap` is isomorphic to the presented group with
`faceGen ↦ of 0`, `vertexGen ↦ of 1`, and `edgeInv ↦ of 0 * of 1`. -/
theorem exists_autMulEquiv_multigraphCayleyMap {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) {a b c : ℤ} {e : ℕ → ℤ}
    (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    let M := multigraphCayleyMap hq hμ hadm
    let hM := (isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ hadm).1
    ∃ (d₀ : M.D) (φ : M.Aut ≃* PresentedGroup (multigraphRelators p k t μ a b c e)),
      φ (M.faceGen hM d₀) = PresentedGroup.of 0 ∧
      φ (M.vertexGen hM d₀) = PresentedGroup.of 1 ∧
      φ (M.edgeInv hM d₀) = PresentedGroup.of 0 * PresentedGroup.of 1 := by
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  let _ : Finite G := finite_presentedGroup_multigraph hq hμ hadm.one_le
  let _ : Fintype G := Fintype.ofFinite G; let _ : DecidableEq G := Classical.decEq G
  let φ := RibbonGraph.autMulEquivCayleyMap (PresentedGroup.of 1 : G)
    ((PresentedGroup.of 0 : G) * PresentedGroup.of 1)
    (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e)
    (multigraph_closure_y_z_eq_top p k t μ a b c e)
  refine ⟨(1 : G), φ, ?_, ?_, ?_⟩
  · change φ ((RibbonGraph.cayleyMap (PresentedGroup.of 1 : G)
      ((PresentedGroup.of 0 : G) * PresentedGroup.of 1)
      (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e)).faceGen _ (1 : G)) = _
    rw [RibbonGraph.autMulEquivCayleyMap_faceGen, mul_inv_cancel_right]
  · exact RibbonGraph.autMulEquivCayleyMap_vertexGen ..
  · exact RibbonGraph.autMulEquivCayleyMap_edgeInv ..

/-- A regular map `M` with base dart `d₀` is isomorphic to `multigraphCayleyMap hq hμ hadm` if and
only if there is a group isomorphism `M.Aut ≃* PresentedGroup (multigraphRelators ...)` sending
`faceGen ↦ of 0` and `vertexGen ↦ of 1`. -/
theorem iso_multigraphCayleyMap_iff {M : RibbonGraph.{0}} (hM : M.IsRegular) (d₀ : M.D)
    {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ)
    {a b c : ℤ} {e : ℕ → ℤ} (hadm : IsAdmissibleMultigraphParams p k t μ a b c e) :
    Nonempty (M.Iso (multigraphCayleyMap hq hμ hadm)) ↔
      ∃ φ : M.Aut ≃* PresentedGroup (multigraphRelators p k t μ a b c e),
        φ (M.faceGen hM d₀) = PresentedGroup.of 0 ∧
        φ (M.vertexGen hM d₀) = PresentedGroup.of 1 := by
  classical
  set G := PresentedGroup (multigraphRelators p k t μ a b c e)
  let _ : Finite G := finite_presentedGroup_multigraph hq hμ hadm.one_le
  let _ : Fintype G := Fintype.ofFinite G; let _ : DecidableEq G := Classical.decEq G
  have hiso := cayleyMap_iso_iff_face_vertex (y₂ := (PresentedGroup.of 1 : G))
    (M.edgeInv_ne_one hM d₀) (M.edgeInv_sq hM d₀) (M.closure_vertexGen_edgeInv_eq_top hM d₀)
    (multigraph_xy_ne_one hq hμ) (multigraph_rel_xy_sq p k t μ a b c e)
  have hfaceM : M.edgeInv hM d₀ * (M.vertexGen hM d₀)⁻¹ = M.faceGen hM d₀ := by
    rw [M.edgeInv_eq_faceGen_mul_vertexGen hM d₀, mul_inv_cancel_right]
  have hfaceG : ((PresentedGroup.of 0 : G) * PresentedGroup.of 1) * (PresentedGroup.of 1)⁻¹ =
      PresentedGroup.of 0 := mul_inv_cancel_right _ _
  rw [hfaceM, hfaceG] at hiso
  constructor
  · rintro ⟨f⟩
    exact hiso.mp ⟨(isoCayleyMap hM d₀).symm.trans f⟩
  · intro h
    obtain ⟨g⟩ := hiso.mpr h
    exact ⟨(isoCayleyMap hM d₀).trans g⟩

/-- Admissibility of the canonical $\mathcal{M}_0$ parameters for even $q = 2^k$. -/
theorem isAdmissible_M0 {p k t : ℕ} [Fact p.Prime] (heven : Even (p ^ k)) (ht : 1 ≤ t)
    (μ : Polynomial (ZMod p)) :
    IsAdmissibleMultigraphParams p k t μ (-1) 0 0 (fun _ ↦ 0) := by
  rw [isAdmissibleMultigraphParams_iff]; refine ⟨ht, fun _ _ _ ↦ by simp, ?_⟩
  simp only [heven, ↓reduceIte]; exact ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩

/-- Admissibility of the canonical $\mathcal{M}_1$ parameters for even $q = 2^k$ and even $t$. -/
theorem isAdmissible_M1 {p k t : ℕ} [Fact p.Prime] (heven : Even (p ^ k))
    (ht_ev : Even t) (ht : 1 ≤ t) (μ : Polynomial (ZMod p)) :
    IsAdmissibleMultigraphParams p k t μ (((t / 2 : ℕ) : ℤ) - 1) 0 ((t / 2 : ℕ) : ℤ)
      (fun _ ↦ 0) := by
  rw [isAdmissibleMultigraphParams_iff]; refine ⟨ht, fun _ _ _ ↦ by simp, ?_⟩
  simp only [heven, ↓reduceIte]
  exact ⟨by simp, Or.inr ⟨ht_ev, by rw [Int.cast_sub, Int.cast_natCast, Int.cast_one],
    by rw [Int.cast_natCast]⟩⟩

/-- Admissibility of the canonical $\mathcal{M}_2$ parameters for odd $t$. -/
theorem isAdmissible_M2 {p k t : ℕ} [Fact p.Prime] (ht_odd : Odd t)
    (μ : Polynomial (ZMod p)) :
    IsAdmissibleMultigraphParams p k t μ
      (if Even (p ^ k) then -1 else if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1)
      (if Even (p ^ k) then 0 else (((p + t) / 2 : ℕ) : ℤ))
      (if Even (p ^ k) then 0 else (coeffLiftSum k μ : ℤ) * (((t + 1) / 2 : ℕ) : ℤ))
      (fun _ ↦ 0) := by
  rw [isAdmissibleMultigraphParams_iff]; refine ⟨ht_odd.pos, fun _ _ _ ↦ by simp, ?_⟩
  by_cases hev : Even (p ^ k)
  · simp only [hev, ↓reduceIte]; exact ⟨by simp, Or.inl ⟨by simp, by simp⟩⟩
  · simp only [hev, ↓reduceIte]
    refine ⟨ht_odd, ?_, by rw [Int.cast_natCast],
      by rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast]⟩
    split_ifs
    · rw [Int.cast_natCast]
    · simp

/-- Canonical orientably-regular $K_q^{(t)}$-map $\mathcal{M}_0(q, t; \mu)$ for even $q = 2^k > 4$
and every $t \ge 1$ ($a = -1$, $b = 0$, $c = 0$, $e_i = 0$). -/
noncomputable def mapM0 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    PaperLib.RibbonGraph.{0} :=
  multigraphCayleyMap hq hμ (isAdmissible_M0 heven ht μ)

/-- Definitional equation for `mapM0`. -/
theorem mapM0_def {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    mapM0 hq heven ht hμ = multigraphCayleyMap hq hμ (isAdmissible_M0 heven ht μ) := by rfl

/-- Canonical orientably-regular $K_q^{(t)}$-map $\mathcal{M}_1(q, t; \mu)$ for even $q = 2^k > 4$
and even $t \ge 2$ ($a = t/2 - 1$, $b = 0$, $c = t/2$, $e_i = 0$). -/
noncomputable def mapM1 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht_ev : Even t) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    PaperLib.RibbonGraph.{0} :=
  multigraphCayleyMap hq hμ (isAdmissible_M1 heven ht_ev ht μ)

/-- Definitional equation for `mapM1`. -/
theorem mapM1_def {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht_ev : Even t) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    mapM1 hq heven ht_ev ht hμ = multigraphCayleyMap hq hμ (isAdmissible_M1 heven ht_ev ht μ) := by
  rfl

/-- Canonical orientably-regular $K_q^{(t)}$-map $\mathcal{M}_2(q, t; \mu)$ for arbitrary
$q = p^k > 4$ and odd $t \ge 1$ (coinciding with `mapM0` when $q$ is even and $t$ is odd). -/
noncomputable def mapM2 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (ht_odd : Odd t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    PaperLib.RibbonGraph.{0} :=
  multigraphCayleyMap hq hμ (isAdmissible_M2 ht_odd μ)

/-- Definitional equation for `mapM2`. -/
theorem mapM2_def {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (ht_odd : Odd t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    mapM2 hq ht_odd hμ = multigraphCayleyMap hq hμ (isAdmissible_M2 ht_odd μ) := by rfl

/-- When $q$ is even and $t$ is odd, $\mathcal{M}_2(q, t; \mu)$ coincides definitionally with
$\mathcal{M}_0(q, t; \mu)$. -/
theorem mapM2_eq_mapM0_of_even {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht_odd : Odd t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    mapM2 hq ht_odd hμ = mapM0 hq heven ht_odd.pos hμ := by
  simp only [mapM2, mapM0, heven, ↓reduceIte]

/-- `mapM0` is an orientably-regular embedding of $K_{p^k}^{(t)}$. -/
theorem isOrientablyRegularCompleteMultigraph_mapM0 {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (heven : Even (p ^ k)) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    IsOrientablyRegularCompleteMultigraph (mapM0 hq heven ht hμ) (p ^ k) t :=
  isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ (isAdmissible_M0 heven ht μ)

/-- `mapM1` is an orientably-regular embedding of $K_{p^k}^{(t)}$. -/
theorem isOrientablyRegularCompleteMultigraph_mapM1 {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (heven : Even (p ^ k)) (ht_ev : Even t) (ht : 1 ≤ t)
    {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    IsOrientablyRegularCompleteMultigraph (mapM1 hq heven ht_ev ht hμ) (p ^ k) t :=
  isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ
    (isAdmissible_M1 heven ht_ev ht μ)

/-- `mapM2` is an orientably-regular embedding of $K_{p^k}^{(t)}$. -/
theorem isOrientablyRegularCompleteMultigraph_mapM2 {p k t : ℕ} [Fact p.Prime]
    (hq : 4 < p ^ k) (ht_odd : Odd t) {μ : Polynomial (ZMod p)}
    (hμ : IsMonicPrimitivePoly p k μ) :
    IsOrientablyRegularCompleteMultigraph (mapM2 hq ht_odd hμ) (p ^ k) t :=
  isOrientablyRegularCompleteMultigraph_multigraphCayleyMap hq hμ (isAdmissible_M2 ht_odd μ)

private lemma four_dvd_even_primePow {p k : ℕ} [Fact p.Prime] (hq : 4 < p ^ k)
    (heven : Even (p ^ k)) : 4 ∣ p ^ k := by
  have hp2 : p = 2 := prime_eq_two_of_even_pow heven; subst hp2
  have hk2 : 2 ≤ k := by by_contra hlt; interval_cases k <;> omega
  exact ⟨2 ^ (k - 2), by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.add_sub_of_le hk2]⟩

private lemma genus_of_type_full {M : RibbonGraph.{0}} {q t : ℕ} (hq : 4 < q) (ht : 1 ≤ t)
    (hFmul : M.faceCount * ((q - 1) * t) = q * (q - 1) * t)
    (hχ : 2 - 2 * (M.genus : ℤ) = (q : ℤ) - (q * (q - 1) * t / 2 : ℕ) + M.faceCount)
    (h4dvd : 4 ∣ q * (q - 1) * t) :
    M.genus = 1 + q * (q - 1) * t / 4 - q ∧
    4 * (M.genus : ℤ) = 4 - 4 * (q : ℤ) + (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) := by
  have hF : M.faceCount = q :=
    Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (by omega : 0 < q - 1) (by omega : 0 < t))
      (by rw [hFmul, mul_assoc])
  obtain ⟨u, hu⟩ := h4dvd
  have hdiv2 : q * (q - 1) * t / 2 = 2 * u := by omega
  have hdiv4 : q * (q - 1) * t / 4 = u := by omega
  rw [hF, hdiv2] at hχ
  have hqZ : (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) = 4 * (u : ℤ) := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hu
    push_cast at h1; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1; exact h1
  push_cast at hχ
  exact ⟨by rw [hdiv4]; omega, by linarith⟩

private lemma genus_of_type_half {M : RibbonGraph.{0}} {q t : ℕ} (hq : 4 < q) (ht : 1 ≤ t)
    (h2dvd_qt : 2 ∣ (q - 1) * t)
    (hFmul : M.faceCount * ((q - 1) * t / 2) = q * (q - 1) * t)
    (hχ : 2 - 2 * (M.genus : ℤ) = (q : ℤ) - (q * (q - 1) * t / 2 : ℕ) + M.faceCount) :
    4 * (M.genus : ℤ) = 4 - 6 * (q : ℤ) + (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) ∧
    (Even q → 4 ∣ q * (q - 1) * t → M.genus = 1 + q * (q - 1) * t / 4 - 3 * q / 2) := by
  obtain ⟨w, hw⟩ := h2dvd_qt
  have hw_pos : 0 < w := by have := Nat.mul_pos (by omega : 0 < q - 1) ht; omega
  have hF : M.faceCount = 2 * q := by
    apply Nat.eq_of_mul_eq_mul_right hw_pos
    rw [show (q - 1) * t / 2 = w by omega] at hFmul
    calc M.faceCount * w = q * (q - 1) * t := hFmul
      _ = 2 * q * w := by rw [mul_assoc, hw]; ring
  have hE : 2 * (q * (q - 1) * t / 2) = q * (q - 1) * t :=
    Nat.mul_div_cancel' (by rw [mul_assoc]; exact dvd_mul_of_dvd_right ⟨w, hw⟩ q)
  have hEZ : 2 * ((q * (q - 1) * t / 2 : ℕ) : ℤ) = (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hE
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ q),
      Nat.cast_one] at h1
    simpa using h1
  rw [hF] at hχ; rw [Nat.cast_mul] at hχ
  have h4g : 4 * (M.genus : ℤ) = 4 - 6 * (q : ℤ) + (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) := by
    have : ((2 : ℕ) : ℤ) = 2 := rfl; rw [this] at hχ; linarith
  refine ⟨h4g, fun ⟨r, hr⟩ ⟨u, hu⟩ ↦ ?_⟩
  have hqZ : (q : ℤ) * ((q : ℤ) - 1) * (t : ℤ) = 4 * (u : ℤ) := by
    have h1 := congrArg (Nat.cast (R := ℤ)) hu
    push_cast at h1; rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h1; exact h1
  rw [show q * (q - 1) * t / 4 = u by omega]; omega

/-- **Table 1, Row 1**: for even $q = 2^k > 4$ and every $t \ge 1$,
$\mathcal{M}_0(q, t; \mu)$ has Schläfli type `{(q - 1) * t, (q - 1) * t}` and Euler-formula genus
$g = 1 - q + q(q - 1)t / 4$. -/
theorem table1_row1 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    SchlafliType (mapM0 hq heven ht hμ) ((p ^ k - 1) * t) ((p ^ k - 1) * t) ∧
    (mapM0 hq heven ht hμ).genus = 1 + p ^ k * (p ^ k - 1) * t / 4 - p ^ k ∧
    4 * ((mapM0 hq heven ht hμ).genus : ℤ) =
      4 - 4 * (p ^ k : ℤ) + (p ^ k : ℤ) * ((p ^ k : ℤ) - 1) * (t : ℤ) := by
  have h := schlafliType_and_genus_multigraphCayleyMap hq hμ (isAdmissible_M0 heven ht μ)
  have hm : expectedFaceLen (p ^ k) * (t / Nat.gcd (-1 : ℤ).natAbs t) = (p ^ k - 1) * t := by
    rw [expectedFaceLen_of_even heven (by omega)]; simp
  rw [hm] at h
  have h4dvd : 4 ∣ p ^ k * (p ^ k - 1) * t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (four_dvd_even_primePow hq heven) _) _
  obtain ⟨hgN, hgZ⟩ := genus_of_type_full hq ht h.2.1 h.2.2 h4dvd
  exact ⟨h.1, hgN, hgZ⟩

/-- **Table 1, Row 2**: for even $q = 2^k > 4$ and $t \equiv 0 \pmod 4$,
$\mathcal{M}_1(q, t; \mu)$ has Schläfli type `{(q - 1) * t, (q - 1) * t}` and Euler-formula genus
$g = 1 - q + q(q - 1)t / 4$. -/
theorem table1_row2 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht4 : 4 ∣ t) (ht : 1 ≤ t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    have ht_ev : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) ht4)
    SchlafliType (mapM1 hq heven ht_ev ht hμ) ((p ^ k - 1) * t) ((p ^ k - 1) * t) ∧
    (mapM1 hq heven ht_ev ht hμ).genus = 1 + p ^ k * (p ^ k - 1) * t / 4 - p ^ k ∧
    4 * ((mapM1 hq heven ht_ev ht hμ).genus : ℤ) =
      4 - 4 * (p ^ k : ℤ) + (p ^ k : ℤ) * ((p ^ k : ℤ) - 1) * (t : ℤ) := by
  have ht_ev : Even t := even_iff_two_dvd.mpr (dvd_trans (by decide : 2 ∣ 4) ht4)
  have h := schlafliType_and_genus_multigraphCayleyMap hq hμ (isAdmissible_M1 heven ht_ev ht μ)
  obtain ⟨r, rfl⟩ := ht4; have hr : 1 ≤ r := by omega
  have hgcd : Nat.gcd (((4 * r / 2 : ℕ) : ℤ) - 1).natAbs (4 * r) = 1 := by
    rw [show 4 * r / 2 = 2 * r by omega,
      show (((2 * r : ℕ) : ℤ) - 1).natAbs = 2 * r - 1 by omega]
    have hcop2 : Nat.Coprime (2 * r - 1) 2 := by rw [Nat.coprime_two_right, Nat.odd_iff]; omega
    have hcopr : Nat.Coprime (2 * r - 1) (2 * r) := by
      rw [show 2 * r = (2 * r - 1) + 1 by omega]; exact Nat.coprime_self_add_right.mpr (by simp)
    rw [show 4 * r = 2 * (2 * r) by ring]; exact (hcop2.mul_right hcopr).gcd_eq_one
  have hm : expectedFaceLen (p ^ k) *
      ((4 * r) / Nat.gcd (((4 * r / 2 : ℕ) : ℤ) - 1).natAbs (4 * r)) = (p ^ k - 1) * (4 * r) := by
    rw [expectedFaceLen_of_even heven (by omega), hgcd, Nat.div_one]
  rw [hm] at h
  have h4dvd : 4 ∣ p ^ k * (p ^ k - 1) * (4 * r) := ⟨p ^ k * (p ^ k - 1) * r, by ring⟩
  obtain ⟨hgN, hgZ⟩ := genus_of_type_full hq ht h.2.1 h.2.2 h4dvd
  exact ⟨h.1, hgN, hgZ⟩

/-- **Table 1, Row 3**: for even $q = 2^k > 4$ and $t \equiv 2 \pmod 4$,
$\mathcal{M}_1(q, t; \mu)$ has Schläfli type `{(q - 1) * t / 2, (q - 1) * t}` and Euler-formula
genus $g = 1 - 3q/2 + q(q - 1)t / 4$. -/
theorem table1_row3 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (heven : Even (p ^ k))
    (ht2 : t % 4 = 2) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    have ht_ev : Even t := even_iff_two_dvd.mpr (by omega)
    have ht : 1 ≤ t := by omega
    SchlafliType (mapM1 hq heven ht_ev ht hμ) ((p ^ k - 1) * t / 2) ((p ^ k - 1) * t) ∧
    (mapM1 hq heven ht_ev ht hμ).genus = 1 + p ^ k * (p ^ k - 1) * t / 4 - 3 * p ^ k / 2 ∧
    4 * ((mapM1 hq heven ht_ev ht hμ).genus : ℤ) =
      4 - 6 * (p ^ k : ℤ) + (p ^ k : ℤ) * ((p ^ k : ℤ) - 1) * (t : ℤ) := by
  have ht_ev : Even t := even_iff_two_dvd.mpr (by omega); have ht : 1 ≤ t := by omega
  have h := schlafliType_and_genus_multigraphCayleyMap hq hμ (isAdmissible_M1 heven ht_ev ht μ)
  set r := t / 4; have htr : t = 4 * r + 2 := by omega
  have hgcd : Nat.gcd (((t / 2 : ℕ) : ℤ) - 1).natAbs t = 2 := by
    rw [htr, show (4 * r + 2) / 2 = 2 * r + 1 by omega,
      show (((2 * r + 1 : ℕ) : ℤ) - 1).natAbs = 2 * r by omega,
      show 4 * r + 2 = 2 * (2 * r + 1) by ring, Nat.gcd_mul_left,
      show 2 * r + 1 = 1 + 2 * r by ring, Nat.gcd_add_mul_right_right, Nat.gcd_one_right, mul_one]
  have hm : expectedFaceLen (p ^ k) * (t / Nat.gcd (((t / 2 : ℕ) : ℤ) - 1).natAbs t) =
      (p ^ k - 1) * t / 2 := by
    rw [expectedFaceLen_of_even heven (by omega), hgcd, htr,
      show 4 * r + 2 = 2 * (2 * r + 1) by ring, Nat.mul_div_cancel_left _ two_pos,
      ← mul_assoc, mul_comm (p ^ k - 1) 2, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  rw [hm] at h
  have h4dvd : 4 ∣ p ^ k * (p ^ k - 1) * t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (four_dvd_even_primePow hq heven) _) _
  have h2dvd : 2 ∣ (p ^ k - 1) * t := dvd_mul_of_dvd_right (by omega) _
  obtain ⟨hgZ, hgN⟩ := genus_of_type_half hq ht h2dvd h.2.1 h.2.2
  exact ⟨h.1, hgN heven h4dvd, hgZ⟩

/-- **Table 1, Row 4**: for $q = p^k > 4$ with $q \equiv 1 \pmod 4$ and odd
$t \ge 1$, $\mathcal{M}_2(q, t; \mu)$ has Schläfli type `{(q - 1) * t, (q - 1) * t}` and
Euler-formula genus $g = 1 - q + q(q - 1)t / 4$. -/
theorem table1_row4 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (hmod : p ^ k % 4 = 1)
    (ht_odd : Odd t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    SchlafliType (mapM2 hq ht_odd hμ) ((p ^ k - 1) * t) ((p ^ k - 1) * t) ∧
    (mapM2 hq ht_odd hμ).genus = 1 + p ^ k * (p ^ k - 1) * t / 4 - p ^ k ∧
    4 * ((mapM2 hq ht_odd hμ).genus : ℤ) =
      4 - 4 * (p ^ k : ℤ) + (p ^ k : ℤ) * ((p ^ k : ℤ) - 1) * (t : ℤ) := by
  have hne : ¬ Even (p ^ k) := fun ⟨u, hu⟩ ↦ by omega
  have h := schlafliType_and_genus_multigraphCayleyMap hq hμ (isAdmissible_M2 ht_odd μ)
  have ha_val : (if Even (p ^ k) then (-1 : ℤ) else
      if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1) = -1 := by
    simp [hne, show p ^ k % 4 ≠ 3 by omega]
  have hm : expectedFaceLen (p ^ k) * (t / Nat.gcd (if Even (p ^ k) then (-1 : ℤ) else
      if p ^ k % 4 = 3 then (((t - 1) / 2 : ℕ) : ℤ) else -1).natAbs t) = (p ^ k - 1) * t := by
    rw [ha_val, expectedFaceLen_of_mod_four_eq_one hmod]; simp
  rw [hm] at h
  have h4dvd : 4 ∣ p ^ k * (p ^ k - 1) * t :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by omega : 4 ∣ p ^ k - 1) _) _
  obtain ⟨hgN, hgZ⟩ := genus_of_type_full hq ht_odd.pos h.2.1 h.2.2 h4dvd
  exact ⟨h.1, hgN, hgZ⟩

/-- **Table 1, Row 5**: for $q = p^k > 4$ with $q \equiv 3 \pmod 4$ and odd
$t \ge 1$, $\mathcal{M}_2(q, t; \mu)$ has Schläfli type `{(q - 1) * t / 2, (q - 1) * t}` and
Euler-formula genus $g = 1 - 3q/2 + q(q - 1)t / 4$ (written integrally as
$4g = 4 - 6q + q(q - 1)t$). -/
theorem table1_row5 {p k t : ℕ} [Fact p.Prime] (hq : 4 < p ^ k) (hmod : p ^ k % 4 = 3)
    (ht_odd : Odd t) {μ : Polynomial (ZMod p)} (hμ : IsMonicPrimitivePoly p k μ) :
    SchlafliType (mapM2 hq ht_odd hμ) ((p ^ k - 1) * t / 2) ((p ^ k - 1) * t) ∧
    4 * ((mapM2 hq ht_odd hμ).genus : ℤ) =
      4 - 6 * (p ^ k : ℤ) + (p ^ k : ℤ) * ((p ^ k : ℤ) - 1) * (t : ℤ) := by
  have hne : ¬ Even (p ^ k) := fun ⟨u, hu⟩ ↦ by omega
  have h := schlafliType_and_genus_multigraphCayleyMap hq hμ (isAdmissible_M2 ht_odd μ)
  obtain ⟨s, rfl⟩ := ht_odd
  have ha_val : (if Even (p ^ k) then (-1 : ℤ) else
      if p ^ k % 4 = 3 then ((((2 * s + 1) - 1) / 2 : ℕ) : ℤ) else -1) = (s : ℤ) := by
    simp [hne, hmod]
  have hgcd : Nat.gcd (s : ℤ).natAbs (2 * s + 1) = 1 := by
    rw [Int.natAbs_natCast, show 2 * s + 1 = 1 + 2 * s by ring, Nat.gcd_add_mul_right_right,
      Nat.gcd_one_right]
  have hm : expectedFaceLen (p ^ k) * ((2 * s + 1) / Nat.gcd (if Even (p ^ k) then (-1 : ℤ) else
      if p ^ k % 4 = 3 then ((((2 * s + 1) - 1) / 2 : ℕ) : ℤ) else -1).natAbs (2 * s + 1)) =
      (p ^ k - 1) * (2 * s + 1) / 2 := by
    rw [ha_val, hgcd, Nat.div_one, expectedFaceLen_of_mod_four_eq_three hmod (by omega)]
    set u := (p ^ k - 1) / 2
    rw [show p ^ k - 1 = 2 * u by omega, mul_assoc, Nat.mul_div_cancel_left _ two_pos]
  rw [hm] at h
  have h2dvd : 2 ∣ (p ^ k - 1) * (2 * s + 1) := dvd_mul_of_dvd_left (by omega) _
  exact ⟨h.1, (genus_of_type_half hq (by omega) h2dvd h.2.1 h.2.2).1⟩

end CanonicalMapsAndTable1

end Papers.arxiv_2311_09666
