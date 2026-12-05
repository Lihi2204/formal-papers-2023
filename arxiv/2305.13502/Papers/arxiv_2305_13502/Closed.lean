module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Anbarloei, "(weakly) (s,n)-closed
   hyperideals", arXiv:2305.13502, https://arxiv.org/abs/2305.13502. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13502.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases

/-!
# Section 2: `(s,n)`-Closed Hyperideals

This module formalizes all Section 2 positive results from *"(weakly) $(s,n)$-closed hyperideals"*
(`arXiv:2305.13502`, lines 104–255), covering the `105ℤ` example, `n`-absorbing `C`-hyperideals,
products and intersections of prime and `(s,n)`-closed hyperideals, prime radical
characterizations, step/monotonicity results for `snClosedSet`, `ω_Q`, and `Ω_Q`, and
lattice identities for `P ⊓ Q`.

## Main declarations

- `example_105_isSNClosed`: `105ℤ` in `ScaledMulHyper ℤ {2, 4}` is `(s, 3)`-closed for all `s`.
- `thm1_isSNClosed_of_isNAbsorbing`: an `n`-absorbing `C`-hyperideal is `(s, n)`-closed.
- `thm2_hyperidealProd_isPrime`: nonempty product of prime hyperideals is `(s, n)`-closed.
- `thm3_hyperidealProd`, `thm3_hyperidealInf`, `cor4_iInf_isSNClosed`: closure under products and
  nonempty intersections.
- `snClosedSet_eq_univ_of_primeRadical_eq`, `remark_primeRadical_eq_iff_snClosedSet_univ`:
  `rad(Q) = Q ↔ C(Q) = univ` for any proper hyperideal `Q`.
- `thm9_snClosedSet_step`, `lem10_isSNClosed_mono`, `thm11_part1`, `thm11_part2`,
  `thm12_omega_step`, `thm13_Omega_step`: step, monotonicity, and stabilization theorems.
- `thm14_omega_inf_le`, `thm14_le_Omega_inf`, `thm15_omega_inf_eq_iff`,
  `thm16_Omega_inf_eq_iff`, `cor17_omega_iff_Omega`: `ω` and `Ω` under intersections.

## Source correspondence

- `main.tex`: Section 2 (L104–L255).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2305_13502

open PaperLib.Hyperring

/-! ### Example (`105ℤ` in `ScaledMulHyper ℤ {2, 4}`) -/

section Example105

private def scaled105Hyperideal : Hyperideal (ScaledMulHyper ℤ ({2, 4} : Set ℤ)) where
  carrier := {x | (105 : ℤ) ∣ x.val}
  zero_mem' := by simp [ScaledMulHyper.val_zero]
  add_mem' {x y} hx hy := by
    change (105 : ℤ) ∣ (x + y).val
    rw [ScaledMulHyper.val_add]
    exact dvd_add hx hy
  neg_mem' {x} hx := by
    change (105 : ℤ) ∣ (-x).val
    rw [ScaledMulHyper.val_neg]
    exact dvd_neg.mpr hx
  hmul_mem_left' {r x} hx z hz := by
    rcases ScaledMulHyper.mem_hmul_iff.mp hz with ⟨a, _, hval⟩
    change (105 : ℤ) ∣ z.val
    rw [hval]
    exact dvd_mul_of_dvd_right hx (r.val * a)
  hmul_mem_right' {r x} hx z hz := by
    rcases ScaledMulHyper.mem_hmul_iff.mp hz with ⟨a, _, hval⟩
    change (105 : ℤ) ∣ z.val
    rw [hval, mul_assoc]
    exact dvd_mul_of_dvd_left hx (a * r.val)

private lemma mem_span_105_iff (x : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) :
    x ∈ Hyperideal.span ({⟨(105 : ℤ)⟩} : Set (ScaledMulHyper ℤ ({2, 4} : Set ℤ))) ↔
      (105 : ℤ) ∣ x.val := by
  constructor
  · intro hx
    have h105 : (⟨(105 : ℤ)⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) ∈ scaled105Hyperideal :=
      dvd_rfl
    have hle :
        Hyperideal.span ({⟨(105 : ℤ)⟩} : Set (ScaledMulHyper ℤ ({2, 4} : Set ℤ))) ≤
          scaled105Hyperideal :=
      Hyperideal.span_le.mpr (Set.singleton_subset_iff.mpr h105)
    exact hle hx
  · rintro ⟨k, hk⟩
    have h105 :
        (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) ∈
          Hyperideal.span ({⟨(105 : ℤ)⟩} : Set (ScaledMulHyper ℤ ({2, 4} : Set ℤ))) :=
      Hyperideal.subset_span (Set.mem_singleton _)
    have hz := zsmul_mem h105 k
    let valHom : ScaledMulHyper ℤ ({2, 4} : Set ℤ) →+ ℤ :=
      { toFun := ScaledMulHyper.val
        map_zero' := ScaledMulHyper.val_zero
        map_add' := ScaledMulHyper.val_add }
    have hval : (k • (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ))).val = 105 * k := by
      have hsm := valHom.map_zsmul k (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ))
      change (k • (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ))).val = k • (105 : ℤ) at hsm
      rw [hsm, smul_eq_mul, mul_comm]
    have heq : k • (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) = x := by
      apply ScaledMulHyper.equiv.symm.injective
      change (k • (⟨105⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ))).val = x.val
      rw [hval, ← hk]
    exact heq ▸ hz

private lemma mem_hpow_scaled24 (a : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) (s : ℕ+) :
    (⟨(2 : ℤ) ^ s.natPred * a.val ^ (s : ℕ)⟩ : ScaledMulHyper ℤ ({2, 4} : Set ℤ)) ∈ hpow a s := by
  induction s using PNat.recOn with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff]
    apply ScaledMulHyper.equiv.symm.injective
    simp [PNat.natPred]
  | succ s ih =>
    rw [hpow_add_one, mem_hmulRight_iff]
    refine ⟨_, ih, ?_⟩
    rw [ScaledMulHyper.mem_hmul_iff]
    refine ⟨2, Or.inl rfl, ?_⟩
    have hpred : (s + 1).natPred = s.natPred + 1 := by
      rw [PNat.natPred, PNat.natPred, PNat.add_coe, PNat.one_coe]
      have hs := s.pos
      omega
    rw [hpred, PNat.add_coe, PNat.one_coe, pow_succ, pow_succ]
    change 2 ^ s.natPred * 2 * (a.val ^ (s : ℕ) * a.val) =
      2 ^ s.natPred * a.val ^ (s : ℕ) * 2 * a.val
    simp only [mul_assoc, mul_left_comm]

private lemma dvd_of_mem_hpow_scaled24 {a z : ScaledMulHyper ℤ ({2, 4} : Set ℤ)} {n : ℕ+}
    (hz : z ∈ hpow a n) : a.val ∣ z.val := by
  induction n using PNat.recOn generalizing z with
  | one =>
    rw [hpow_one, Set.mem_singleton_iff] at hz
    subst hz
    exact dvd_rfl
  | succ n _ =>
    rw [hpow_add_one, mem_hmulRight_iff] at hz
    rcases hz with ⟨u, _, hzu⟩
    rcases ScaledMulHyper.mem_hmul_iff.mp hzu with ⟨c, _, hval⟩
    rw [hval]
    exact dvd_mul_left a.val (u.val * c)

private lemma dvd_105_of_prime_dvd {p : ℕ} (hp : p.Prime) (hp2 : ¬ p ∣ 2)
    {k m : ℕ} {x : ℤ} (hdvd : (p : ℤ) ∣ (2 : ℤ) ^ k * x ^ m) : (p : ℤ) ∣ x := by
  have hnat : p ∣ 2 ^ k * x.natAbs ^ m := by
    have h := Int.natAbs_dvd_natAbs.mpr hdvd
    simpa [Int.natAbs_mul, Int.natAbs_pow] using h
  rcases hp.dvd_mul.mp hnat with h2 | hx
  · exact absurd (hp.dvd_of_dvd_pow h2) hp2
  · exact Int.natCast_dvd.mpr (hp.dvd_of_dvd_pow hx)

/-- **Section 2, Example (L110–112)**: in `ScaledMulHyper ℤ {2, 4}`, the hyperideal
`105ℤ = span {⟨105⟩}` is `(s, 3)`-closed for every `s : ℕ+`. -/
theorem example_105_isSNClosed (s : ℕ+) :
    IsSNClosed
      (Hyperideal.span ({⟨(105 : ℤ)⟩} : Set (ScaledMulHyper ℤ ({2, 4} : Set ℤ)))) s 3 := by
  rw [isSNClosed_iff]
  refine ⟨?_, fun a ha z hz ↦ ?_⟩
  · rw [Hyperideal.isProper_iff_exists_not_mem]
    refine ⟨⟨1⟩, ?_⟩
    rw [mem_span_105_iff]
    change ¬ (105 : ℤ) ∣ 1
    omega
  · have hmem := ha (mem_hpow_scaled24 a s)
    rw [SetLike.mem_coe, mem_span_105_iff] at hmem
    have h3 : (3 : ℤ) ∣ a.val := dvd_105_of_prime_dvd (by decide) (by decide)
      (dvd_trans ⟨35, by norm_num⟩ hmem)
    have h5 : (5 : ℤ) ∣ a.val := dvd_105_of_prime_dvd (by decide) (by decide)
      (dvd_trans ⟨21, by norm_num⟩ hmem)
    have h7 : (7 : ℤ) ∣ a.val := dvd_105_of_prime_dvd (by decide) (by decide)
      (dvd_trans ⟨15, by norm_num⟩ hmem)
    have h105 : (105 : ℤ) ∣ a.val := by
      rcases h3 with ⟨c3, hc3⟩
      rcases h5 with ⟨c5, hc5⟩
      rcases h7 with ⟨c7, hc7⟩
      exact ⟨-c3 + c5 + c7, by omega⟩
    rw [SetLike.mem_coe, mem_span_105_iff]
    exact dvd_trans h105 (dvd_of_mem_hpow_scaled24 hz)

end Example105

/-! ### Theorems 1–3, Corollary 4, and Radical Inclusion -/

section FinHelpers

private lemma hmulFin_cast {G : Type*} [HyperMul G] {m m' : ℕ} (h : m = m')
    (f : Fin (m' + 1) → G) :
    hmulFin (fun i : Fin (m + 1) ↦ f (i.cast (by rw [h]))) = hmulFin f := by
  subst h
  rfl

private lemma cast_succAbove {k m : ℕ} (h : k + 1 = m) (i : Fin (m + 1)) (j : Fin (k + 1)) :
    (i.succAbove (j.cast h)).cast (by rw [h]) = (i.cast (by rw [h])).succAbove j := by
  subst h
  rfl

private lemma hmulFin_snoc_const_last {G : Type*} {k : ℕ} (a b : G) :
    (fun j : Fin (k + 1) ↦
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin (k + 1) ↦ a) b ((Fin.last (k + 1)).succAbove j)) =
      fun _ ↦ a := by
  ext j
  simp [Fin.succAbove_last]

private lemma hmulFin_snoc_const_ne_last {G : Type*} {m : ℕ} (a b : G) {i : Fin (m + 2)}
    (hi : i ≠ Fin.last (m + 1)) :
    (fun j : Fin (m + 1) ↦
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin (m + 1) ↦ a) b (i.succAbove j)) =
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin m ↦ a) b := by
  obtain ⟨i', hi'⟩ := Fin.exists_castSucc_eq.mpr hi
  subst hi'
  ext j
  rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
  · by_cases hlt : j'.castSucc.castSucc < i'.castSucc
    · simp [Fin.succAbove, hlt, Fin.snoc]
    · simp [Fin.succAbove, hlt, Fin.snoc]
  · have hnot : ¬ (Fin.last m).castSucc < i'.castSucc := by
      have : i'.val ≤ m := Nat.le_of_lt_succ i'.isLt
      exact not_lt.mpr (by simpa [Fin.le_def])
    simp [Fin.succAbove, hnot, Fin.snoc]

private lemma hmulFin_snoc_one {G : Type*} (a b : G) {i : Fin 2} (hi : i ≠ Fin.last 1) :
    (fun j : Fin 1 ↦
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin 1 ↦ a) b (i.succAbove j)) = fun _ ↦ b := by
  ext j
  have hj0 : j = 0 := Subsingleton.elim _ _
  have hi0 : i = 0 := by
    fin_cases i
    · rfl
    · exact absurd rfl hi
  subst hj0; subst hi0
  rfl

private lemma hmulFin_singleton {G : Type*} [HyperMul G] (b : G) :
    hmulFin (fun _ : Fin 1 ↦ b) = {b} := by
  rw [hmulFin_def, List.ofFn_zero, hmulList₁_nil]

private lemma hmulFin_snoc_zero {G : Type*} [HyperMul G] {k : ℕ} (hk : k = 0) (a b : G)
    {i : Fin (k + 2)} (hi : i ≠ Fin.last (k + 1)) :
    hmulFin (fun j : Fin (k + 1) ↦
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin (k + 1) ↦ a) b (i.succAbove j)) = {b} := by
  subst hk
  rw [hmulFin_snoc_one a b hi, hmulFin_singleton]

private lemma hmulFin_snoc_succ {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G] {k r : ℕ}
    (hr : k = r + 1)
    (a b : G) {i : Fin (k + 2)} (hi : i ≠ Fin.last (k + 1)) :
    hmulFin (fun j : Fin (k + 1) ↦
      Fin.snoc (α := fun _ ↦ G) (fun _ : Fin (k + 1) ↦ a) b (i.succAbove j)) =
      hmulRight (hmulPowSucc a r) b := by
  subst hr
  rw [hmulFin_snoc_const_ne_last a b hi, hmulFin_snoc, hmulFin_const]

end FinHelpers

section StructureTheorems
variable {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]

private lemma thm1_step_sub {Q : Hyperideal G} {n s s1 m : ℕ+} (hQ : Q.IsCHyperideal)
    (habs : IsNAbsorbing Q n) {a b : G} (hb : b ∈ hpow a m) (hnm : n + m = s)
    (hnm1 : (n : ℕ) + (m : ℕ) = (s1 : ℕ) + 1) (has : hpow a s ⊆ (Q : Set G)) :
    hpow a n ⊆ (Q : Set G) ∨ hpow a s1 ⊆ (Q : Set G) := by
  have hk : n.natPred + 1 = (n : ℕ) := PNat.natPred_add_one n
  let f₀ : Fin (n.natPred + 2) → G := Fin.snoc (fun _ : Fin (n.natPred + 1) ↦ a) b
  let f : Fin (n + 1) → G := fun i ↦ f₀ (i.cast (by rw [← hk]))
  have hfsub : hmulFin f ⊆ (Q : Set G) := by
    rw [hmulFin_cast hk.symm f₀, hmulFin_snoc, hmulFin_const, ← hpow_def]
    intro z hz
    obtain ⟨u, hu, hzu⟩ := mem_hmulRight_iff.mp hz
    have hmem : z ∈ hmulSet (hpow a n) (hpow a m) :=
      mem_hmulSet_iff.mpr ⟨u, hu, b, hb, hzu⟩
    rw [hmulSet_hpow, hnm] at hmem
    exact has hmem
  obtain ⟨i, hi⟩ := (isNAbsorbing_iff.mp habs).2 f hfsub
  let i₀ : Fin (n.natPred + 2) := i.cast (by rw [← hk])
  have hi₀ : hmulFin (fun j : Fin (n.natPred + 1) ↦ f₀ (i₀.succAbove j)) ⊆ (Q : Set G) := by
    have hfun : (fun j : Fin (n.natPred + 1) ↦ f (i.succAbove (j.cast hk))) =
        fun j : Fin (n.natPred + 1) ↦ f₀ (i₀.succAbove j) := by
      ext j
      exact congrArg f₀ (cast_succAbove hk i j)
    rwa [← hfun]
  by_cases hilast : i₀ = Fin.last (n.natPred + 1)
  · left
    rw [hilast, hmulFin_snoc_const_last, hmulFin_const, ← hpow_def] at hi₀
    exact hi₀
  · right
    rcases Nat.eq_zero_or_pos n.natPred with hk0 | hkpos
    · have hms1 : m = s1 := PNat.eq (by omega)
      rw [hmulFin_snoc_zero hk0 a b hilast, Set.singleton_subset_iff] at hi₀
      rw [hpow_eq_hmulList₁]
      exact hQ a (List.replicate s1.natPred a)
        ⟨b, by rw [← hpow_eq_hmulList₁, ← hms1]; exact hb, hi₀⟩
    · obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hkpos)
      let n' : ℕ+ := ⟨r + 1, Nat.succ_pos r⟩
      have hsub' : hmulRight (hpow a n') b ⊆ (Q : Set G) := by
        rw [hmulFin_snoc_succ hr a b hilast] at hi₀
        rwa [hpow_def]
      have hn'm : n' + m = s1 := PNat.eq (by
        rw [PNat.add_coe]
        change (r + 1) + (m : ℕ) = (s1 : ℕ)
        omega)
      obtain ⟨u, hu⟩ := hpow_nonempty a n'
      obtain ⟨w, hw⟩ := MultiplicativeHyperring.hmul_nonempty u b
      have hwR : w ∈ hmulRight (hpow a n') b := mem_hmulRight_iff.mpr ⟨u, hu, hw⟩
      have hwS : w ∈ hpow a s1 := by
        rw [← hn'm, ← hmulSet_hpow]
        exact mem_hmulSet_iff.mpr ⟨u, hu, b, hb, hw⟩
      rw [hpow_eq_hmulList₁]
      exact hQ a (List.replicate s1.natPred a)
        ⟨w, by rw [← hpow_eq_hmulList₁]; exact hwS, hsub' hwR⟩

private lemma thm1_aux {Q : Hyperideal G} {n : ℕ+} (hQ : Q.IsCHyperideal)
    (habs : IsNAbsorbing Q n) {a : G} :
    ∀ (d : ℕ) (s : ℕ+), (s : ℕ) - (n : ℕ) ≤ d →
      hpow a s ⊆ (Q : Set G) → hpow a n ⊆ (Q : Set G) := by
  intro d
  induction d with
  | zero =>
    intro s hs has
    have hs' : (s : ℕ) ≤ (n : ℕ) := by omega
    exact hpow_subset_hyperideal_of_le (Subtype.mk_le_mk.mpr hs') has
  | succ d ih =>
    intro s hs has
    by_cases hle : s ≤ n
    · exact hpow_subset_hyperideal_of_le hle has
    · have hns : n < s := lt_of_not_ge hle
      have hns' : (n : ℕ) < (s : ℕ) := hns
      have hs2 : 2 ≤ (s : ℕ) := by
        have := n.pos
        omega
      let s1 : ℕ+ := ⟨(s : ℕ) - 1, by omega⟩
      let m : ℕ+ := ⟨(s : ℕ) - (n : ℕ), Nat.sub_pos_of_lt hns⟩
      have hnm : n + m = s := PNat.eq (by rw [PNat.add_coe]; exact Nat.add_sub_of_le hns.le)
      have hnm1 : (n : ℕ) + (m : ℕ) = (s1 : ℕ) + 1 := by
        change (n : ℕ) + ((s : ℕ) - (n : ℕ)) = ((s : ℕ) - 1) + 1
        omega
      obtain ⟨b, hb⟩ := hpow_nonempty a m
      rcases thm1_step_sub hQ habs hb hnm hnm1 has with hdone | hs1
      · exact hdone
      · exact ih s1 (by change ((s : ℕ) - 1) - (n : ℕ) ≤ d; omega) hs1

/-- **Section 2, Theorem 1 (, L114–116)**: every `n`-absorbing `C`-hyperideal of `G` is
`(s, n)`-closed for all `s : ℕ+`. -/
theorem thm1_isSNClosed_of_isNAbsorbing {Q : Hyperideal G} {n : ℕ+}
    (hQ : Q.IsCHyperideal) (habs : IsNAbsorbing Q n) (s : ℕ+) : IsSNClosed Q s n :=
  isSNClosed_iff.mpr ⟨(isNAbsorbing_iff.mp habs).1,
    fun _ ha ↦ thm1_aux hQ habs ((s : ℕ) - (n : ℕ)) s le_rfl ha⟩

private lemma isPrimeHyperideal_mem_of_hpow_subset {P : Hyperideal G}
    (hP : P.IsPrimeHyperideal) {a : G} {s : ℕ+} (hs : hpow a s ⊆ (P : Set G)) : a ∈ P := by
  induction s using PNat.recOn with
  | one =>
    rw [hpow_one, Set.singleton_subset_iff] at hs
    exact hs
  | succ s ih =>
    rw [hpow_add_one] at hs
    by_cases ha : a ∈ P
    · exact ha
    · apply ih
      intro y hy
      have hmul : HyperMul.hmul y a ⊆ (P : Set G) := fun z hz ↦
        hs (mem_hmulRight_iff.mpr ⟨y, hy, hz⟩)
      rcases hP.mem_or_mem hmul with hyP | haP
      · exact hyP
      · exact absurd haP ha

/-- **Section 2, Theorem 2 (, L120–122)**: if `Q` and all `Q' ∈ Qs` are prime
hyperideals, then `hyperidealProd Q Qs` is `(s, n)`-closed whenever
`min s ⟨Qs.length + 1, _⟩ ≤ n`. -/
theorem thm2_hyperidealProd_isPrime {Q : Hyperideal G} {Qs : List (Hyperideal G)}
    (hQ : Q.IsPrimeHyperideal) (hQs : ∀ Q' ∈ Qs, Q'.IsPrimeHyperideal)
    {s n : ℕ+} (hmin : min s ⟨Qs.length + 1, Nat.succ_pos _⟩ ≤ n) :
    IsSNClosed (hyperidealProd Q Qs) s n := by
  rw [isSNClosed_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [Hyperideal.isProper_def]
    exact ne_top_of_le_ne_top (Hyperideal.isProper_def Q ▸ hQ.isProper)
      (hyperidealProd_le_head Q Qs)
  · have haQ : a ∈ Q :=
      isPrimeHyperideal_mem_of_hpow_subset hQ
        (ha.trans (Hyperideal.le_iff_subset.mp (hyperidealProd_le_head Q Qs)))
    have haQs : ∀ Q' ∈ Qs, a ∈ Q' := fun Q' hQ' ↦
      isPrimeHyperideal_mem_of_hpow_subset (hQs Q' hQ')
        (ha.trans (Hyperideal.le_iff_subset.mp (hyperidealProd_le_mem hQ')))
    rcases min_le_iff.mp hmin with hsn | htn
    · exact hpow_subset_hyperideal_of_le hsn ha
    · exact hpow_subset_hyperideal_of_le htn (hpow_subset_hyperidealProd Qs haQ haQs)

private def pnatSumRec (nQ : ℕ+) : List (Hyperideal G × ℕ+ × ℕ+) → ℕ+
  | [] => nQ
  | p :: ps => nQ + pnatSumRec p.2.2 ps

private lemma foldl_add_eq_pnatSumRec (nQ : ℕ+) (qs : List (Hyperideal G × ℕ+ × ℕ+)) :
    qs.foldl (fun acc p ↦ acc + p.2.2) nQ = pnatSumRec nQ qs := by
  induction qs generalizing nQ with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons, pnatSumRec]
    have hshift : ∀ (a b : ℕ+) (l : List (Hyperideal G × ℕ+ × ℕ+)),
        l.foldl (fun acc q ↦ acc + q.2.2) (a + b) =
          a + l.foldl (fun acc q ↦ acc + q.2.2) b := by
      intro a b l
      induction l generalizing a b with
      | nil => rfl
      | cons q qs' ih' =>
        simp only [List.foldl_cons]
        rw [add_assoc, ih']
    rw [hshift, ih]

private lemma le_foldl_min_iff {s sQ : ℕ+} {qs : List (Hyperideal G × ℕ+ × ℕ+)} :
    s ≤ qs.foldl (fun acc p ↦ min acc p.2.1) sQ ↔ s ≤ sQ ∧ ∀ p ∈ qs, s ≤ p.2.1 := by
  induction qs generalizing sQ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, le_min_iff]
    tauto

private lemma foldl_max_le_iff {nQ n : ℕ+} {qs : List (Hyperideal G × ℕ+ × ℕ+)} :
    qs.foldl (fun acc p ↦ max acc p.2.2) nQ ≤ n ↔ nQ ≤ n ∧ ∀ p ∈ qs, p.2.2 ≤ n := by
  induction qs generalizing nQ with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, max_le_iff]
    tauto

private lemma le_foldl_max_head (nQ : ℕ+) (qs : List (Hyperideal G × ℕ+ × ℕ+)) :
    nQ ≤ qs.foldl (fun acc p ↦ max acc p.2.2) nQ :=
  (foldl_max_le_iff.mp le_rfl).1

private lemma le_foldl_max_mem {nQ : ℕ+} {qs : List (Hyperideal G × ℕ+ × ℕ+)}
    {p : Hyperideal G × ℕ+ × ℕ+} (hp : p ∈ qs) :
    p.2.2 ≤ qs.foldl (fun acc q ↦ max acc q.2.2) nQ :=
  (foldl_max_le_iff.mp le_rfl).2 p hp

private lemma foldl_inf_le_head (Q : Hyperideal G) (qs : List (Hyperideal G × ℕ+ × ℕ+)) :
    qs.foldl (fun acc p ↦ acc ⊓ p.1) Q ≤ Q := by
  induction qs generalizing Q with
  | nil => exact le_rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact (ih (Q ⊓ p.1)).trans inf_le_left

private lemma mem_foldl_inf_iff {x : G} {Q : Hyperideal G}
    {qs : List (Hyperideal G × ℕ+ × ℕ+)} :
    x ∈ qs.foldl (fun acc p ↦ acc ⊓ p.1) Q ↔ x ∈ Q ∧ ∀ p ∈ qs, x ∈ p.1 := by
  induction qs generalizing Q with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, Hyperideal.mem_inf]
    tauto

private lemma hpow_pnatSumRec_subset_hyperidealProd {a : G} :
    ∀ (qs : List (Hyperideal G × ℕ+ × ℕ+)) (Q : Hyperideal G) (nQ : ℕ+),
      hpow a nQ ⊆ (Q : Set G) → (∀ p ∈ qs, hpow a p.2.2 ⊆ (p.1 : Set G)) →
        hpow a (pnatSumRec nQ qs) ⊆ (hyperidealProd Q (qs.map Prod.fst) : Set G)
  | [], _, _, hQ, _ => by
    simp only [pnatSumRec, List.map_nil, hyperidealProd_nil]
    exact hQ
  | p :: ps, Q, nQ, hQ, hqs => by
    have hp : hpow a p.2.2 ⊆ (p.1 : Set G) := hqs p (by simp)
    have hps : ∀ q ∈ ps, hpow a q.2.2 ⊆ (q.1 : Set G) := fun q hq ↦ hqs q (by simp [hq])
    have ih := hpow_pnatSumRec_subset_hyperidealProd ps p.1 p.2.2 hp hps
    simp only [pnatSumRec, List.map_cons, hyperidealProd_cons]
    rw [← hmulSet_hpow]
    exact (hmulSet_mono hQ ih).trans (hmulSet_subset_hyperidealMul _ _)

/-- **Section 2, Theorem 3(i) (, L126–130)**: the hyperideal product of a nonempty
list `(Q, sQ, nQ) :: qs` of `(sᵢ, nᵢ)`-closed hyperideals is `(s, n)`-closed whenever
`s ≤ inf sᵢ` and `min s (sum nᵢ) ≤ n`. -/
theorem thm3_hyperidealProd {Q : Hyperideal G} {sQ nQ : ℕ+}
    {qs : List (Hyperideal G × ℕ+ × ℕ+)}
    (hQ : IsSNClosed Q sQ nQ) (hqs : ∀ p ∈ qs, IsSNClosed p.1 p.2.1 p.2.2)
    {s n : ℕ+}
    (hs : s ≤ qs.foldl (fun acc p ↦ min acc p.2.1) sQ)
    (hn : min s (qs.foldl (fun acc p ↦ acc + p.2.2) nQ) ≤ n) :
    IsSNClosed (hyperidealProd Q (qs.map Prod.fst)) s n := by
  rw [isSNClosed_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [Hyperideal.isProper_def]
    exact ne_top_of_le_ne_top (Hyperideal.isProper_def Q ▸ (isSNClosed_iff.mp hQ).1)
      (hyperidealProd_le_head Q (qs.map Prod.fst))
  · obtain ⟨hsQ, hsqs⟩ := le_foldl_min_iff.mp hs
    have haQ : hpow a nQ ⊆ (Q : Set G) :=
      (isSNClosed_iff.mp hQ).2 a (hpow_subset_hyperideal_of_le hsQ
        (ha.trans (Hyperideal.le_iff_subset.mp (hyperidealProd_le_head Q _))))
    have haqs : ∀ p ∈ qs, hpow a p.2.2 ⊆ (p.1 : Set G) := fun p hp ↦
      (isSNClosed_iff.mp (hqs p hp)).2 a (hpow_subset_hyperideal_of_le (hsqs p hp)
        (ha.trans (Hyperideal.le_iff_subset.mp
          (hyperidealProd_le_mem (List.mem_map_of_mem hp)))))
    rw [foldl_add_eq_pnatSumRec] at hn
    rcases min_le_iff.mp hn with hsn | hsum
    · exact hpow_subset_hyperideal_of_le hsn ha
    · exact hpow_subset_hyperideal_of_le hsum
        (hpow_pnatSumRec_subset_hyperidealProd qs Q nQ haQ haqs)

/-- **Section 2, Theorem 3(ii) (, L126–132)**: the intersection of a nonempty list
`(Q, sQ, nQ) :: qs` of `(sᵢ, nᵢ)`-closed hyperideals is `(s, n)`-closed whenever `s ≤ inf sᵢ`
and `min s (sup nᵢ) ≤ n`. -/
theorem thm3_hyperidealInf {Q : Hyperideal G} {sQ nQ : ℕ+}
    {qs : List (Hyperideal G × ℕ+ × ℕ+)}
    (hQ : IsSNClosed Q sQ nQ) (hqs : ∀ p ∈ qs, IsSNClosed p.1 p.2.1 p.2.2)
    {s n : ℕ+}
    (hs : s ≤ qs.foldl (fun acc p ↦ min acc p.2.1) sQ)
    (hn : min s (qs.foldl (fun acc p ↦ max acc p.2.2) nQ) ≤ n) :
    IsSNClosed (qs.foldl (fun acc p ↦ acc ⊓ p.1) Q) s n := by
  rw [isSNClosed_iff]
  refine ⟨?_, fun a ha ↦ ?_⟩
  · rw [Hyperideal.isProper_def]
    exact ne_top_of_le_ne_top (Hyperideal.isProper_def Q ▸ (isSNClosed_iff.mp hQ).1)
      (foldl_inf_le_head Q qs)
  · obtain ⟨hsQ, hsqs⟩ := le_foldl_min_iff.mp hs
    have haQ : hpow a nQ ⊆ (Q : Set G) :=
      (isSNClosed_iff.mp hQ).2 a
        (hpow_subset_hyperideal_of_le hsQ fun z hz ↦ (mem_foldl_inf_iff.mp (ha hz)).1)
    have haqs : ∀ p ∈ qs, hpow a p.2.2 ⊆ (p.1 : Set G) := fun p hp ↦
      (isSNClosed_iff.mp (hqs p hp)).2 a (hpow_subset_hyperideal_of_le (hsqs p hp) fun z hz ↦
        (mem_foldl_inf_iff.mp (ha hz)).2 p hp)
    rcases min_le_iff.mp hn with hsn | hsup
    · exact hpow_subset_hyperideal_of_le hsn ha
    · have hsup' :
          hpow a (qs.foldl (fun acc p ↦ max acc p.2.2) nQ) ⊆
            ((qs.foldl (fun acc p ↦ acc ⊓ p.1) Q : Hyperideal G) : Set G) := by
        intro z hz
        rw [SetLike.mem_coe, mem_foldl_inf_iff]
        refine ⟨?_, fun p hp ↦ ?_⟩
        · exact hpow_subset_hyperideal_of_le (le_foldl_max_head nQ qs) haQ hz
        · exact hpow_subset_hyperideal_of_le (le_foldl_max_mem hp) (haqs p hp) hz
      exact hpow_subset_hyperideal_of_le hsup hsup'

/-- **Section 2, Corollary 4 (, L138–140)**: any nonempty intersection `⨅ i, Q i` of
`(s, n)`-closed hyperideals is `(s, n)`-closed. -/
theorem cor4_iInf_isSNClosed {ι : Sort*} [Nonempty ι] {Q : ι → Hyperideal G} {s n : ℕ+}
    (hQ : ∀ i, IsSNClosed (Q i) s n) : IsSNClosed (⨅ i, Q i) s n := by
  rw [isSNClosed_iff]
  refine ⟨?_, fun a ha z hz ↦ ?_⟩
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    rw [Hyperideal.isProper_def]
    exact ne_top_of_le_ne_top (Hyperideal.isProper_def (Q i₀) ▸ (isSNClosed_iff.mp (hQ i₀)).1)
      (iInf_le Q i₀)
  · rw [SetLike.mem_coe, Hyperideal.mem_iInf]
    intro i
    exact (isSNClosed_iff.mp (hQ i)).2 a (ha.trans (Hyperideal.le_iff_subset.mp (iInf_le Q i))) hz

/-- Binary intersection of `(s, n)`-closed hyperideals is `(s, n)`-closed. -/
lemma isSNClosed_inf {P Q : Hyperideal G} {s n : ℕ+}
    (hP : IsSNClosed P s n) (hQ : IsSNClosed Q s n) : IsSNClosed (P ⊓ Q) s n := by
  have heq : P ⊓ Q = ⨅ b : Bool, cond b P Q := by
    apply le_antisymm
    · exact le_iInf fun b ↦ by cases b <;> simp [inf_le_left, inf_le_right]
    · exact le_inf (iInf_le (fun b ↦ cond b P Q) true) (iInf_le (fun b ↦ cond b P Q) false)
  rw [heq]
  exact cor4_iInf_isSNClosed fun b ↦ by cases b <;> assumption

/-- If `P` is proper, then `P ⊓ Q` is proper. -/
lemma isProper_inf_left {P : Hyperideal G} (hP : P.IsProper) (Q : Hyperideal G) :
    (P ⊓ Q).IsProper := by
  rw [Hyperideal.isProper_def] at hP ⊢
  exact ne_top_of_le_ne_top hP inf_le_left

/-- **Section 2, Remark (L178, inclusion)**: for any proper hyperideal `Q`,
`{(s, n) | s ≤ n} ⊆ snClosedSet Q`. -/
lemma subset_snClosedSet_of_le {Q : Hyperideal G} (hQ : Q.IsProper) :
    {p : ℕ+ × ℕ+ | p.1 ≤ p.2} ⊆ snClosedSet Q := by
  rintro ⟨s, n⟩ hle
  rw [mem_snClosedSet_iff, isSNClosed_iff]
  exact ⟨hQ, fun _ ha ↦ hpow_subset_hyperideal_of_le hle ha⟩

/-- **Section 2, Remark (L178, forward)**: if `Q` is proper and `Q.primeRadical = Q`, then
`snClosedSet Q = Set.univ`. -/
theorem snClosedSet_eq_univ_of_primeRadical_eq {Q : Hyperideal G}
    (hQ : Q.IsProper) (hrad : Q.primeRadical = Q) : snClosedSet Q = Set.univ := by
  ext ⟨s, n⟩
  simp only [Set.mem_univ, iff_true, mem_snClosedSet_iff, isSNClosed_iff]
  refine ⟨hQ, fun a ha ↦ ?_⟩
  have ha_rad : a ∈ Q.primeRadical := by
    rw [Hyperideal.mem_primeRadical_iff]
    intro P hP hQP
    exact isPrimeHyperideal_mem_of_hpow_subset hP
      (ha.trans (Hyperideal.le_iff_subset.mp hQP))
  rw [hrad] at ha_rad
  have h1n : (1 : ℕ+) ≤ n := Subtype.mk_le_mk.mpr n.pos
  exact hpow_subset_hyperideal_of_le h1n
    (by rw [hpow_one, Set.singleton_subset_iff]; exact ha_rad)

end StructureTheorems

/-! ### Prime Radical Equivalence (L178) -/

section PrimeRadicalEquiv
variable {G : Type*} [AddCommGroup G] [CommMultiplicativeHyperring G]

private lemma hmulSet_sup_span_subset {P : Hyperideal G} {a b : G}
    (hab : HyperMul.hmul a b ⊆ (P : Set G)) :
    hmulSet ((P ⊔ Hyperideal.span {a} : Hyperideal G) : Set G)
        ((P ⊔ Hyperideal.span {b} : Hyperideal G) : Set G) ⊆ (P : Set G) := by
  have hbcol : Hyperideal.span {b} ≤ P.colonElem a := by
    rw [Hyperideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      Hyperideal.mem_colonElem_iff, CommMultiplicativeHyperring.hmul_comm]
    exact hab
  have hacol : Hyperideal.span {a} ≤ P.colon (Hyperideal.span {b}) := by
    rw [Hyperideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Hyperideal.mem_colon_iff]
    intro v hv
    rw [CommMultiplicativeHyperring.hmul_comm]
    exact (Hyperideal.mem_colonElem_iff).mp (hbcol hv)
  rintro z hz
  rcases mem_hmulSet_iff.mp hz with ⟨x₁, hx₁, x₂, hx₂, hzx⟩
  rcases Hyperideal.mem_sup.mp hx₁ with ⟨p₁, hp₁, u, hu, rfl⟩
  rcases Hyperideal.mem_sup.mp hx₂ with ⟨p₂, hp₂, v, hv, rfl⟩
  have hz₁ := MultiplicativeHyperring.add_hmul_subset (p₂ + v) p₁ u hzx
  rcases hz₁ with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  have hw₁P : w₁ ∈ P := P.hmul_subset_right hp₁ (p₂ + v) hw₁
  have hz₂ := MultiplicativeHyperring.hmul_add_subset u p₂ v hw₂
  rcases hz₂ with ⟨w₂₁, hw₂₁, w₂₂, hw₂₂, rfl⟩
  have hw₂₁P : w₂₁ ∈ P := P.hmul_subset_left u hp₂ hw₂₁
  have hw₂₂P : w₂₂ ∈ P := ((Hyperideal.mem_colon_iff).mp (hacol hu) v hv) hw₂₂
  exact P.add_mem hw₁P (P.add_mem hw₂₁P hw₂₂P)

/-- **Section 2, Remark (L178)**: for any proper hyperideal `Q` of a commutative multiplicative
hyperring `G`, `Q.primeRadical = Q ↔ snClosedSet Q = Set.univ`. -/
theorem remark_primeRadical_eq_iff_snClosedSet_univ {Q : Hyperideal G} (hQ : Q.IsProper) :
    Q.primeRadical = Q ↔ snClosedSet Q = Set.univ := by
  classical
  constructor
  · exact snClosedSet_eq_univ_of_primeRadical_eq hQ
  · intro huniv
    apply le_antisymm _ (Hyperideal.le_primeRadical Q)
    intro x hx
    by_contra hxQ
    have h21 : IsSNClosed Q 2 1 :=
      mem_snClosedSet_iff.mp (huniv ▸ Set.mem_univ ((2 : ℕ+), (1 : ℕ+)))
    have hstep : ∀ y : G, y ∉ Q → ∃ w : G, w ∈ HyperMul.hmul y y ∧ w ∉ Q := by
      intro y hy
      by_contra hnone
      push Not at hnone
      have hy2 : hpow y 2 ⊆ (Q : Set G) := by
        rw [hpow_two]
        exact hnone
      have hy1 : hpow y 1 ⊆ (Q : Set G) := (isSNClosed_iff.mp h21).2 y hy2
      rw [hpow_one, Set.singleton_subset_iff] at hy1
      exact hy hy1
    let step : {y : G // y ∉ Q} → {y : G // y ∉ Q} := fun y ↦
      ⟨(hstep y.1 y.2).choose, (hstep y.1 y.2).choose_spec.2⟩
    let zRec : ℕ → {y : G // y ∉ Q} := Nat.rec ⟨x, hxQ⟩ fun _ y ↦ step y
    let z : ℕ → G := fun k ↦ (zRec k).1
    have hz0 : z 0 = x := rfl
    have hz_notQ : ∀ k : ℕ, z k ∉ Q := fun k ↦ (zRec k).2
    have hz_succ : ∀ k : ℕ, z (k + 1) ∈ HyperMul.hmul (z k) (z k) := fun k ↦
      (hstep (z k) (hz_notQ k)).choose_spec.1
    have hz_add : ∀ {I : Hyperideal G} {k : ℕ} (d : ℕ), z k ∈ I → z (k + d) ∈ I := by
      intro I k d hk
      induction d with
      | zero => simpa using hk
      | succ d ih =>
        rw [← Nat.add_assoc]
        exact I.hmul_subset_left (z (k + d)) ih (hz_succ (k + d))
    let S : Set (Hyperideal G) := {I : Hyperideal G | Q ≤ I ∧ ∀ k : ℕ, z k ∉ I}
    have hzorn : ∃ P : Hyperideal G, Q ≤ P ∧ Maximal (fun I ↦ I ∈ S) P := by
      refine zorn_le_nonempty₀ S ?_ Q ⟨le_rfl, hz_notQ⟩
      intro c hcS hcChain y hyc
      have hdir : ∀ i j : c, ∃ k : c, i.1 ≤ k.1 ∧ j.1 ≤ k.1 := by
        intro i j
        rcases hcChain.total i.2 j.2 with hij | hji
        · exact ⟨j, hij, le_rfl⟩
        · exact ⟨i, le_rfl, hji⟩
      have : Nonempty c := ⟨⟨y, hyc⟩⟩
      let U : Hyperideal G := Hyperideal.directedUnion (fun i : c ↦ i.1) hdir
      have hsup : U = ⨆ i : c, i.1 := Hyperideal.directedUnion_eq_iSup _ hdir
      refine ⟨U, ⟨?_, ?_⟩, fun w hwc ↦ ?_⟩
      · exact (hcS hyc).1.trans (hsup ▸ le_iSup (fun i : c ↦ i.1) ⟨y, hyc⟩)
      · intro k hkU
        rcases Hyperideal.mem_directedUnion.mp hkU with ⟨i, hi⟩
        exact (hcS i.2).2 k hi
      · exact hsup ▸ le_iSup (fun i : c ↦ i.1) ⟨w, hwc⟩
    obtain ⟨P, hQP, hPmax⟩ := hzorn
    have hPprime : P.IsPrimeHyperideal := by
      rw [Hyperideal.isPrimeHyperideal_iff]
      refine ⟨?_, fun a b hab ↦ ?_⟩
      · rw [Hyperideal.isProper_def]
        intro htop
        apply hPmax.1.2 0
        rw [htop]
        exact Hyperideal.mem_top (z 0)
      · by_contra hboth
        push Not at hboth
        obtain ⟨haP, hbP⟩ := hboth
        have hex_z : ∀ c : G, c ∉ P →
            ∃ k : ℕ, z k ∈ (P ⊔ Hyperideal.span {c} : Hyperideal G) := by
          intro c hcP
          by_contra hnone
          push Not at hnone
          have hmemS : P ⊔ Hyperideal.span {c} ∈ S := ⟨hQP.trans le_sup_left, hnone⟩
          have hleP : P ⊔ Hyperideal.span {c} ≤ P := hPmax.2 hmemS le_sup_left
          exact hcP (hleP (Hyperideal.le_iff_subset.mp le_sup_right
            (Hyperideal.subset_span (Set.mem_singleton c))))
        obtain ⟨i, hi⟩ := hex_z a haP
        obtain ⟨j, hj⟩ := hex_z b hbP
        let m : ℕ := max i j
        have hmi : z m ∈ (P ⊔ Hyperideal.span {a} : Hyperideal G) := by
          have hadd : i + (m - i) = m := Nat.add_sub_of_le (le_max_left i j)
          rw [← hadd]
          exact hz_add (m - i) hi
        have hmj : z m ∈ (P ⊔ Hyperideal.span {b} : Hyperideal G) := by
          have hadd : j + (m - j) = m := Nat.add_sub_of_le (le_max_right i j)
          rw [← hadd]
          exact hz_add (m - j) hj
        apply hPmax.1.2 (m + 1)
        exact hmulSet_sup_span_subset hab (mem_hmulSet_iff.mpr ⟨z m, hmi, z m, hmj, hz_succ m⟩)
    have hxP : x ∈ P := (Hyperideal.mem_primeRadical_iff.mp hx) P hPprime hQP
    exact hPmax.1.2 0 (hz0 ▸ hxP)

end PrimeRadicalEquiv

/-! ### Theorems 9–17 and Monotonicity/Lattice Properties -/

section ClosedLattice
variable {G : Type*} [AddCommGroup G] [MultiplicativeHyperring G]

private def pnatAddNat (s : ℕ+) (k : ℕ) : ℕ+ := ⟨(s : ℕ) + k, Nat.add_pos_left s.pos k⟩

private lemma pnatAddNat_zero (s : ℕ+) : pnatAddNat s 0 = s :=
  PNat.eq (Nat.add_zero s)

private lemma pnatAddNat_succ (s : ℕ+) (k : ℕ) : pnatAddNat s (k + 1) = pnatAddNat s k + 1 :=
  PNat.eq (by change (s : ℕ) + (k + 1) = (s : ℕ) + k + 1; omega)

private lemma pnatAddNat_add_two (s : ℕ+) (k : ℕ) :
    pnatAddNat s (k + 2) = pnatAddNat s k + 2 :=
  PNat.eq (by change (s : ℕ) + (k + 2) = (s : ℕ) + k + 2; omega)

private lemma le_pnatAddNat (s : ℕ+) (k : ℕ) : s ≤ pnatAddNat s k :=
  Subtype.mk_le_mk.mpr (Nat.le_add_right _ _)

private lemma pnatAddNat_sub {s t : ℕ+} (hlt : s < t) : pnatAddNat s ((t : ℕ) - s) = t :=
  PNat.eq (Nat.add_sub_of_le hlt.le)

/-- **Section 2, Theorem 9 (, L180–182)**: if `(s, n), (s + 1, n + 1) ∈ snClosedSet Q`
and `s ≠ n`, then `(s + 1, n) ∈ snClosedSet Q`. -/
theorem thm9_snClosedSet_step {Q : Hyperideal G} {s n : ℕ+}
    (h1 : (s, n) ∈ snClosedSet Q) (h2 : (s + 1, n + 1) ∈ snClosedSet Q) (hne : s ≠ n) :
    (s + 1, n) ∈ snClosedSet Q := by
  rw [mem_snClosedSet_iff, isSNClosed_iff] at h1 h2 ⊢
  rcases lt_trichotomy s n with hlt | heq | hgt
  · have hs1n : s + 1 ≤ n := by
      change ((s + 1 : ℕ+) : ℕ) ≤ (n : ℕ)
      rw [PNat.add_coe, PNat.one_coe]
      exact hlt
    exact ⟨h1.1, fun _ ha ↦ hpow_subset_hyperideal_of_le hs1n ha⟩
  · exact absurd heq hne
  · refine ⟨h1.1, fun a ha ↦ ?_⟩
    have hn1s : n + 1 ≤ s := by
      change ((n + 1 : ℕ+) : ℕ) ≤ (s : ℕ)
      rw [PNat.add_coe, PNat.one_coe]
      exact hgt
    exact h1.2 a (hpow_subset_hyperideal_of_le hn1s (h2.2 a ha))

/-- **Section 2, Lemma 10 (, L186–188)**: `(s, n)`-closedness is antitone in `s` and
monotone in `n`. -/
lemma lem10_isSNClosed_mono {Q : Hyperideal G} {s n s' n' : ℕ+}
    (h : IsSNClosed Q s n) (hs : s' ≤ s) (hn : n ≤ n') : IsSNClosed Q s' n' := by
  rw [isSNClosed_iff] at h ⊢
  exact ⟨h.1, fun _ ha ↦
    hpow_subset_hyperideal_of_le hn (h.2 _ (hpow_subset_hyperideal_of_le hs ha))⟩

/-- For a proper hyperideal `Q`, `omega Q s ≤ n ↔ IsSNClosed Q s n`. -/
lemma omega_le_iff_isSNClosed {Q : Hyperideal G} (hQ : Q.IsProper) (s n : ℕ+) :
    omega Q s ≤ n ↔ IsSNClosed Q s n :=
  ⟨fun h ↦ lem10_isSNClosed_mono (isSNClosed_omega hQ s) le_rfl h, omega_le_of_isSNClosed⟩

/-- For a proper hyperideal `Q`, `IsSNClosed Q s n ↔ (s : ℕ∞) ≤ Omega Q n`. -/
lemma isSNClosed_iff_coe_le_Omega {Q : Hyperideal G} (hQ : Q.IsProper) (s n : ℕ+) :
    IsSNClosed Q s n ↔ (s : ℕ∞) ≤ Omega Q n := by
  constructor
  · exact coe_le_Omega_of_isSNClosed
  · intro hle
    by_cases htop : Omega Q n = ⊤
    · obtain ⟨t, hst, ht⟩ := exists_ge_isSNClosed_of_Omega_eq_top htop s
      exact lem10_isSNClosed_mono ht hst le_rfl
    · obtain ⟨t, ht, hcl⟩ :=
        exists_eq_Omega_of_lt_top hQ (lt_top_iff_ne_top.mpr htop)
      have hst : s ≤ t := by
        rw [← ht] at hle
        exact Subtype.mk_le_mk.mpr (ENat.natCast_le_natCast.mp hle)
      exact lem10_isSNClosed_mono hcl hst le_rfl

/-- `omega Q` is monotone on `ℕ+`. -/
lemma omega_mono {Q : Hyperideal G} (hQ : Q.IsProper) : Monotone (omega Q) := by
  intro s₁ s₂ hs
  rw [omega_le_iff_isSNClosed hQ]
  exact lem10_isSNClosed_mono (isSNClosed_omega hQ s₂) hs le_rfl

/-- `Omega Q` is monotone on `ℕ+`. -/
lemma Omega_mono {Q : Hyperideal G} : Monotone (Omega Q) := by
  intro n₁ n₂ hn
  rw [Omega_def]
  refine sSup_le ?_
  rintro _ ⟨s, rfl, hs⟩
  exact coe_le_Omega_of_isSNClosed (lem10_isSNClosed_mono hs le_rfl hn)

private lemma thm11_part1_step {Q : Hyperideal G} (hQC : Q.IsCHyperideal) {n : ℕ+}
    (hn1 : IsSNClosed Q n 2) (hn2 : IsSNClosed Q (n + 1) 2) (hn3 : 3 ≤ n) :
    IsSNClosed Q (n + 2) 2 := by
  rw [isSNClosed_iff]
  refine ⟨(isSNClosed_iff.mp hn1).1, fun a ha ↦ ?_⟩
  have h2n : n + 2 ≤ 2 * n := by
    change ((n + 2 : ℕ+) : ℕ) ≤ ((2 * n : ℕ+) : ℕ)
    have : 3 ≤ (n : ℕ) := hn3
    rw [PNat.add_coe, PNat.mul_coe]
    change (n : ℕ) + 2 ≤ 2 * (n : ℕ)
    omega
  have ha2n : hpow a (2 * n) ⊆ (Q : Set G) := hpow_subset_hyperideal_of_le h2n ha
  obtain ⟨x, hx⟩ := hpow_nonempty a 2
  have hxn : hpow x n ⊆ (Q : Set G) := (hpow_subset_hpow_mul hx n).trans ha2n
  have hx2 : hpow x 2 ⊆ (Q : Set G) := (isSNClosed_iff.mp hn1).2 x hxn
  obtain ⟨w, hw⟩ := hpow_nonempty x 2
  have hw4 : w ∈ hpow a 4 := hpow_subset_hpow_mul hx 2 hw
  have ha4 : hpow a 4 ⊆ (Q : Set G) := by
    rw [hpow_eq_hmulList₁]
    exact hQC a (List.replicate (4 : ℕ+).natPred a)
      ⟨w, by rw [← hpow_eq_hmulList₁]; exact hw4, hx2 hw⟩
  have h4n1 : (4 : ℕ+) ≤ n + 1 := by
    change 4 ≤ ((n + 1 : ℕ+) : ℕ)
    have : 3 ≤ (n : ℕ) := hn3
    rw [PNat.add_coe, PNat.one_coe]
    omega
  exact (isSNClosed_iff.mp hn2).2 a (hpow_subset_hyperideal_of_le h4n1 ha4)

/-- **Section 2, Theorem 11(i) (, L192–195)**: for a proper `C`-hyperideal `Q`, if
`Q` is `(n, 2)`- and `(n + 1, 2)`-closed with `3 ≤ n`, then `Q` is `(t, 2)`-closed for all `t`. -/
theorem thm11_part1 {Q : Hyperideal G} (hQC : Q.IsCHyperideal) {n : ℕ+}
    (hn1 : IsSNClosed Q n 2) (hn2 : IsSNClosed Q (n + 1) 2) (hn3 : 3 ≤ n) :
    ∀ t : ℕ+, IsSNClosed Q t 2 := by
  have hall : ∀ k : ℕ,
      IsSNClosed Q (pnatAddNat n k) 2 ∧ IsSNClosed Q (pnatAddNat n (k + 1)) 2 := by
    intro k
    induction k with
    | zero =>
      rw [pnatAddNat_zero, pnatAddNat_succ, pnatAddNat_zero]
      exact ⟨hn1, hn2⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [pnatAddNat_succ] at ih
      rw [pnatAddNat_add_two]
      exact thm11_part1_step hQC ih.1 ih.2 (hn3.trans (le_pnatAddNat n k))
  intro t
  by_cases hle : t ≤ n
  · exact lem10_isSNClosed_mono hn1 hle le_rfl
  · rw [← pnatAddNat_sub (lt_of_not_ge hle)]
    exact (hall ((t : ℕ) - n)).1

private lemma thm11_part2_step {Q : Hyperideal G} (hQC : Q.IsCHyperideal) {s n : ℕ+}
    (hsn : IsSNClosed Q s n) (h2n : 2 * n ≤ s) : IsSNClosed Q (s + 1) n := by
  rw [isSNClosed_iff]
  refine ⟨(isSNClosed_iff.mp hsn).1, fun a ha ↦ ?_⟩
  have hs1 : s + 1 ≤ 2 * s := by
    change ((s + 1 : ℕ+) : ℕ) ≤ ((2 * s : ℕ+) : ℕ)
    have := s.pos
    rw [PNat.add_coe, PNat.one_coe, PNat.mul_coe]
    change (s : ℕ) + 1 ≤ 2 * (s : ℕ)
    omega
  have ha2s : hpow a (2 * s) ⊆ (Q : Set G) := hpow_subset_hyperideal_of_le hs1 ha
  obtain ⟨x, hx⟩ := hpow_nonempty a 2
  have hxs : hpow x s ⊆ (Q : Set G) := (hpow_subset_hpow_mul hx s).trans ha2s
  have hxn : hpow x n ⊆ (Q : Set G) := (isSNClosed_iff.mp hsn).2 x hxs
  obtain ⟨w, hw⟩ := hpow_nonempty x n
  have hw2n : w ∈ hpow a (2 * n) := hpow_subset_hpow_mul hx n hw
  have ha2n : hpow a (2 * n) ⊆ (Q : Set G) := by
    rw [hpow_eq_hmulList₁]
    exact hQC a (List.replicate (2 * n).natPred a)
      ⟨w, by rw [← hpow_eq_hmulList₁]; exact hw2n, hxn hw⟩
  exact (isSNClosed_iff.mp hsn).2 a (hpow_subset_hyperideal_of_le h2n ha2n)

/-- **Section 2, Theorem 11(ii) (, L196–198)**: for a proper `C`-hyperideal `Q`, if
`Q` is `(s, n)`-closed with `2 * n ≤ s`, then `Q` is `(t, n)`-closed for all `t : ℕ+`. -/
theorem thm11_part2 {Q : Hyperideal G} (hQC : Q.IsCHyperideal) {s n : ℕ+}
    (hsn : IsSNClosed Q s n) (h2n : 2 * n ≤ s) : ∀ t : ℕ+, IsSNClosed Q t n := by
  have hall : ∀ k : ℕ, IsSNClosed Q (pnatAddNat s k) n := by
    intro k
    induction k with
    | zero => rwa [pnatAddNat_zero]
    | succ k ih =>
      rw [pnatAddNat_succ]
      exact thm11_part2_step hQC ih (h2n.trans (le_pnatAddNat s k))
  intro t
  by_cases hle : t ≤ s
  · exact lem10_isSNClosed_mono hsn hle le_rfl
  · rw [← pnatAddNat_sub (lt_of_not_ge hle)]
    exact hall ((t : ℕ) - s)

/-- **Section 2, Theorem 12 (, L208–210)**: if `omega Q s < s`, then either
`omega Q (s + 1) = omega Q s` or `omega Q s + 2 ≤ omega Q (s + 1)`. -/
theorem thm12_omega_step {Q : Hyperideal G} (hQ : Q.IsProper) {s : ℕ+}
    (hlt : omega Q s < s) :
    omega Q (s + 1) = omega Q s ∨ omega Q s + 2 ≤ omega Q (s + 1) := by
  have hmono : omega Q s ≤ omega Q (s + 1) := omega_mono hQ (by
    change (s : ℕ) ≤ ((s + 1 : ℕ+) : ℕ)
    rw [PNat.add_coe, PNat.one_coe]
    omega)
  by_contra hnot
  push Not at hnot
  obtain ⟨hne, hlt2⟩ := hnot
  have heq : omega Q (s + 1) = omega Q s + 1 := by
    apply PNat.eq
    have h1 : (omega Q s : ℕ) ≤ (omega Q (s + 1) : ℕ) := hmono
    have h2 : (omega Q (s + 1) : ℕ) ≠ (omega Q s : ℕ) := fun h ↦ hne (PNat.eq h)
    have h3 : (omega Q (s + 1) : ℕ) < (omega Q s : ℕ) + 2 := by
      have hlt2' : (omega Q (s + 1) : ℕ) < ((omega Q s + 2 : ℕ+) : ℕ) := hlt2
      simpa [PNat.add_coe] using hlt2'
    rw [PNat.add_coe, PNat.one_coe]
    omega
  have hcl1 : (s, omega Q s) ∈ snClosedSet Q := mem_snClosedSet_iff.mpr (isSNClosed_omega hQ s)
  have hcl2 : (s + 1, omega Q s + 1) ∈ snClosedSet Q := by
    rw [mem_snClosedSet_iff, ← heq]
    exact isSNClosed_omega hQ (s + 1)
  have hstep := thm9_snClosedSet_step hcl1 hcl2 (ne_of_gt hlt)
  have hle : omega Q (s + 1) ≤ omega Q s := omega_le_of_isSNClosed (mem_snClosedSet_iff.mp hstep)
  have hcontr : ((omega Q s + 1 : ℕ+) : ℕ) ≤ (omega Q s : ℕ) := by
    rw [← heq]
    exact hle
  rw [PNat.add_coe, PNat.one_coe] at hcontr
  omega

/-- **Section 2, Theorem 13 (, L214–216)**: if `(n : ℕ∞) < Omega Q n`, then either
`Omega Q (n + 1) = Omega Q n` or `Omega Q n + 2 ≤ Omega Q (n + 1)`. -/
theorem thm13_Omega_step {Q : Hyperideal G} (hQ : Q.IsProper) {n : ℕ+}
    (hlt : (n : ℕ∞) < Omega Q n) :
    Omega Q (n + 1) = Omega Q n ∨ Omega Q n + 2 ≤ Omega Q (n + 1) := by
  have hmono : Omega Q n ≤ Omega Q (n + 1) := Omega_mono (by
    change (n : ℕ) ≤ ((n + 1 : ℕ+) : ℕ)
    rw [PNat.add_coe, PNat.one_coe]
    omega)
  by_cases htop1 : Omega Q n = ⊤
  · left
    rw [htop1] at hmono ⊢
    exact top_le_iff.mp hmono
  · obtain ⟨s, hs, hcl1⟩ := exists_eq_Omega_of_lt_top hQ (lt_top_iff_ne_top.mpr htop1)
    by_cases htop2 : Omega Q (n + 1) = ⊤
    · right
      rw [htop2]
      exact le_top
    · obtain ⟨t, ht, hcl2⟩ := exists_eq_Omega_of_lt_top hQ (lt_top_iff_ne_top.mpr htop2)
      have hst : s ≤ t := by
        rw [← hs, ← ht] at hmono
        exact Subtype.mk_le_mk.mpr (ENat.natCast_le_natCast.mp hmono)
      by_cases heq : s = t
      · left
        rw [← ht, ← hs, heq]
      · by_cases hge2 : s + 2 ≤ t
        · right
          rw [← hs, ← ht]
          have h2' : (s : ℕ) + 2 ≤ (t : ℕ) := by
            have hge2' : ((s + 2 : ℕ+) : ℕ) ≤ (t : ℕ) := hge2
            simpa [PNat.add_coe] using hge2'
          exact_mod_cast h2'
        · exfalso
          have hts1 : t = s + 1 := by
            apply PNat.eq
            have h1 : (s : ℕ) ≤ (t : ℕ) := hst
            have h2 : (s : ℕ) ≠ (t : ℕ) := fun h ↦ heq (PNat.eq h)
            have h3 : ¬ (s : ℕ) + 2 ≤ (t : ℕ) := by
              intro hle2
              apply hge2
              have h2c : ((s + 2 : ℕ+) : ℕ) = (s : ℕ) + 2 := by rw [PNat.add_coe]; rfl
              exact Subtype.mk_le_mk.mpr (h2c ▸ hle2)
            rw [PNat.add_coe, PNat.one_coe]
            omega
          have hns : s ≠ n := by
            intro hsn
            rw [← hs, hsn] at hlt
            exact lt_irrefl _ hlt
          have hcl2' : (s + 1, n + 1) ∈ snClosedSet Q := by
            rw [mem_snClosedSet_iff, ← hts1]
            exact hcl2
          have hstep := thm9_snClosedSet_step (mem_snClosedSet_iff.mpr hcl1) hcl2' hns
          have hle : ((s + 1 : ℕ+) : ℕ∞) ≤ Omega Q n :=
            coe_le_Omega_of_isSNClosed (mem_snClosedSet_iff.mp hstep)
          rw [← hs] at hle
          have hcontr : (s : ℕ) + 1 ≤ (s : ℕ) := by
            have := ENat.natCast_le_natCast.mp hle
            rw [PNat.add_coe, PNat.one_coe] at this
            exact this
          omega

/-- **Section 2, Theorem 14(i) (, L221–224)**: for proper hyperideals `P` and `Q`,
`omega (P ⊓ Q) ≤ omega P ⊔ omega Q`. -/
theorem thm14_omega_inf_le {P Q : Hyperideal G} (hP : P.IsProper) (hQ : Q.IsProper) :
    omega (P ⊓ Q) ≤ omega P ⊔ omega Q := by
  intro s
  let m : ℕ+ := omega P s ⊔ omega Q s
  have hPm : IsSNClosed P s m :=
    lem10_isSNClosed_mono (isSNClosed_omega hP s) le_rfl le_sup_left
  have hQm : IsSNClosed Q s m :=
    lem10_isSNClosed_mono (isSNClosed_omega hQ s) le_rfl le_sup_right
  exact omega_le_of_isSNClosed (isSNClosed_inf hPm hQm)

/-- **Section 2, Theorem 14(ii) (, L221–227)**: for proper hyperideals `P` and `Q`,
`Omega P ⊓ Omega Q ≤ Omega (P ⊓ Q)`. -/
theorem thm14_le_Omega_inf {P Q : Hyperideal G} (hP : P.IsProper) (hQ : Q.IsProper) :
    Omega P ⊓ Omega Q ≤ Omega (P ⊓ Q) := by
  intro n
  change Omega P n ⊓ Omega Q n ≤ Omega (P ⊓ Q) n
  by_cases htop : Omega P n ⊓ Omega Q n = ⊤
  · rw [htop, top_le_iff]
    obtain ⟨htopP, htopQ⟩ := min_eq_top.mp htop
    by_contra hne
    obtain ⟨t, ht, _⟩ :=
      exists_eq_Omega_of_lt_top (isProper_inf_left hP Q) (lt_top_iff_ne_top.mpr hne)
    obtain ⟨t₁, ht₁, hcl1⟩ := exists_ge_isSNClosed_of_Omega_eq_top htopP (t + 1)
    obtain ⟨t₂, ht₂, hcl2⟩ := exists_ge_isSNClosed_of_Omega_eq_top htopQ (t + 1)
    have hP' := lem10_isSNClosed_mono hcl1 ht₁ le_rfl
    have hQ' := lem10_isSNClosed_mono hcl2 ht₂ le_rfl
    have hle := coe_le_Omega_of_isSNClosed (isSNClosed_inf hP' hQ')
    rw [← ht] at hle
    have hcontr : (t : ℕ) + 1 ≤ (t : ℕ) := by
      have := ENat.natCast_le_natCast.mp hle
      rw [PNat.add_coe, PNat.one_coe] at this
      exact this
    omega
  · have hn_le : (n : ℕ∞) ≤ Omega P n ⊓ Omega Q n :=
      le_min (le_Omega_self hP n) (le_Omega_self hQ n)
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp htop
    have hkpos : 0 < k := by
      have hn1 : (1 : ℕ∞) ≤ (n : ℕ∞) := by exact_mod_cast n.pos
      have hk1 : (1 : ℕ∞) ≤ (k : ℕ∞) := hk.symm ▸ hn1.trans hn_le
      exact ENat.natCast_le_natCast.mp hk1
    let s : ℕ+ := ⟨k, hkpos⟩
    have hs : (s : ℕ∞) = Omega P n ⊓ Omega Q n := hk
    have hsP : IsSNClosed P s n :=
      (isSNClosed_iff_coe_le_Omega hP s n).mpr (hs.symm ▸ min_le_left _ _)
    have hsQ : IsSNClosed Q s n :=
      (isSNClosed_iff_coe_le_Omega hQ s n).mpr (hs.symm ▸ min_le_right _ _)
    rw [← hs]
    exact coe_le_Omega_of_isSNClosed (isSNClosed_inf hsP hsQ)

/-- **Section 2, Theorem 15 (, L234–236)**: for proper hyperideals `P` and `Q`,
`omega (P ⊓ Q) = omega P ⊔ omega Q ↔ snClosedSet P ∩ snClosedSet Q = snClosedSet (P ⊓ Q)`. -/
theorem thm15_omega_inf_eq_iff {P Q : Hyperideal G} (hP : P.IsProper) (hQ : Q.IsProper) :
    omega (P ⊓ Q) = omega P ⊔ omega Q ↔
      snClosedSet P ∩ snClosedSet Q = snClosedSet (P ⊓ Q) := by
  have hPQ : (P ⊓ Q).IsProper := isProper_inf_left hP Q
  constructor
  · intro heq
    ext ⟨s, n⟩
    simp only [Set.mem_inter_iff, mem_snClosedSet_iff]
    constructor
    · rintro ⟨hsP, hsQ⟩
      exact isSNClosed_inf hsP hsQ
    · intro hsPQ
      have hle : omega (P ⊓ Q) s ≤ n := omega_le_of_isSNClosed hsPQ
      rw [heq] at hle
      have hsup : omega P s ≤ n ∧ omega Q s ≤ n := sup_le_iff.mp hle
      exact ⟨(omega_le_iff_isSNClosed hP s n).mp hsup.1,
        (omega_le_iff_isSNClosed hQ s n).mp hsup.2⟩
  · intro hset
    apply le_antisymm (thm14_omega_inf_le hP hQ)
    intro s
    have hcl : (s, omega (P ⊓ Q) s) ∈ snClosedSet (P ⊓ Q) :=
      mem_snClosedSet_iff.mpr (isSNClosed_omega hPQ s)
    rw [← hset, Set.mem_inter_iff, mem_snClosedSet_iff, mem_snClosedSet_iff] at hcl
    exact sup_le (omega_le_of_isSNClosed hcl.1) (omega_le_of_isSNClosed hcl.2)

/-- **Section 2, Theorem 16 (, L242–244)**: for proper hyperideals `P` and `Q`,
`Omega (P ⊓ Q) = Omega P ⊓ Omega Q ↔ snClosedSet P ∩ snClosedSet Q = snClosedSet (P ⊓ Q)`. -/
theorem thm16_Omega_inf_eq_iff {P Q : Hyperideal G} (hP : P.IsProper) (hQ : Q.IsProper) :
    Omega (P ⊓ Q) = Omega P ⊓ Omega Q ↔
      snClosedSet P ∩ snClosedSet Q = snClosedSet (P ⊓ Q) := by
  constructor
  · intro heq
    ext ⟨s, n⟩
    simp only [Set.mem_inter_iff, mem_snClosedSet_iff]
    constructor
    · rintro ⟨hsP, hsQ⟩
      exact isSNClosed_inf hsP hsQ
    · intro hsPQ
      have hle : (s : ℕ∞) ≤ Omega (P ⊓ Q) n := coe_le_Omega_of_isSNClosed hsPQ
      rw [heq] at hle
      have hinf : (s : ℕ∞) ≤ Omega P n ∧ (s : ℕ∞) ≤ Omega Q n := le_inf_iff.mp hle
      exact ⟨(isSNClosed_iff_coe_le_Omega hP s n).mpr hinf.1,
        (isSNClosed_iff_coe_le_Omega hQ s n).mpr hinf.2⟩
  · intro hset
    apply le_antisymm _ (thm14_le_Omega_inf hP hQ)
    intro n
    rw [Omega_def]
    refine sSup_le ?_
    rintro _ ⟨s, rfl, hsPQ⟩
    have hmem : (s, n) ∈ snClosedSet (P ⊓ Q) := mem_snClosedSet_iff.mpr hsPQ
    rw [← hset, Set.mem_inter_iff, mem_snClosedSet_iff, mem_snClosedSet_iff] at hmem
    exact le_inf (coe_le_Omega_of_isSNClosed hmem.1) (coe_le_Omega_of_isSNClosed hmem.2)

/-- **Section 2, Corollary 17 (, L250–252)**: for proper hyperideals `P` and `Q`,
`omega (P ⊓ Q) = omega P ⊔ omega Q ↔ Omega (P ⊓ Q) = Omega P ⊓ Omega Q`. -/
theorem cor17_omega_iff_Omega {P Q : Hyperideal G} (hP : P.IsProper) (hQ : Q.IsProper) :
    omega (P ⊓ Q) = omega P ⊔ omega Q ↔ Omega (P ⊓ Q) = Omega P ⊓ Omega Q :=
  (thm15_omega_inf_eq_iff hP hQ).trans (thm16_Omega_inf_eq_iff hP hQ).symm

end ClosedLattice

end Papers.arxiv_2305_13502
