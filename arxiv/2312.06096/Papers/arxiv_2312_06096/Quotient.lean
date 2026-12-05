module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, "On quotients of numerical
   semigroups for almost arithmetic progressions", arXiv:2312.06096,
   https://arxiv.org/abs/2312.06096, DOI: https://doi.org/10.1142/S0218196725500341. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Quotient Numerical Semigroups and Coprime Residue-Class Apéry Formulas

Formalization of the Section 1 background (`lines 134–150`) and Section 2 Apéry-set
preliminaries (, `lines 221–236`) of Feihu Liu,
*On quotients of numerical semigroups for almost arithmetic progressions*, `arXiv:2312.06096`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2312_06096.numericalQuotient`, `Papers.arxiv_2312_06096.numericalQuotient_def`,
  `Papers.arxiv_2312_06096.mem_numericalQuotient_iff`,
  `Papers.arxiv_2312_06096.le_numericalQuotient`,
  `Papers.arxiv_2312_06096.isNumericalSemigroup_numericalQuotient`,
  `Papers.arxiv_2312_06096.numericalQuotient_eq_top_iff`: quotient submonoids `S / p`,
  closure, and the triviality criterion `S / p = ⊤ ↔ p ∈ S`.
- `Papers.arxiv_2312_06096.propModSemigroup`, `Papers.arxiv_2312_06096.propModSemigroup_def`,
  `Papers.arxiv_2312_06096.mem_propModSemigroup_iff`,
  `Papers.arxiv_2312_06096.isNumericalSemigroup_propModSemigroup`: proportionally modular
  numerical semigroups `S(a, b, c)`.
- `Papers.arxiv_2312_06096.numericalQuotient_closure_pair`,
  `Papers.arxiv_2312_06096.numericalFrobenius_closure_pair`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_closure_pair`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_closure_pair`: Sylvester and Rosales
  two-generator quotient Frobenius and genus formulas.
- `Papers.arxiv_2312_06096.aperyElem`, `Papers.arxiv_2312_06096.aperyElem_def`,
  `Papers.arxiv_2312_06096.aperyElem_zero_mod`, `Papers.arxiv_2312_06096.aperyElem_mod`,
  `Papers.arxiv_2312_06096.isLeast_aperyElem`,
  `Papers.arxiv_2312_06096.aperySet_eq_image_aperyElem_mul`,
  `Papers.arxiv_2312_06096.injOn_aperyElem_mul`,
  `Papers.arxiv_2312_06096.numericalFrobenius_eq_sup_aperyElem_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_eq_sum_aperyElem_mul_div`,
  `Papers.arxiv_2312_06096.numericalGenus_cast_rat_eq_aperyElem_mul`: indexed Apéry elements `N_r`
  and coprime residue-class reindexing of Selmer's Frobenius and genus formulas.

## Source correspondence

Specification file: `main.tex` (`arXiv:2312.06096`).

- Section 1 (`lines 141–150`):
  `Papers.arxiv_2312_06096.numericalQuotient`, `Papers.arxiv_2312_06096.propModSemigroup`,
  `Papers.arxiv_2312_06096.le_numericalQuotient`,
  `Papers.arxiv_2312_06096.isNumericalSemigroup_numericalQuotient`,
  `Papers.arxiv_2312_06096.numericalQuotient_eq_top_iff`,
  `Papers.arxiv_2312_06096.isNumericalSemigroup_propModSemigroup`,
  `Papers.arxiv_2312_06096.numericalQuotient_closure_pair`,
  `Papers.arxiv_2312_06096.numericalFrobenius_closure_pair`,
  `Papers.arxiv_2312_06096.numericalFrobenius_numericalQuotient_closure_pair`,
  `Papers.arxiv_2312_06096.numericalGenus_numericalQuotient_closure_pair`.
- Section 2 (, `lines 221–236`):
  `Papers.arxiv_2312_06096.aperyElem`,
  `Papers.arxiv_2312_06096.aperySet_eq_image_aperyElem_mul`,
  `Papers.arxiv_2312_06096.numericalFrobenius_eq_sup_aperyElem_mul`,
  `Papers.arxiv_2312_06096.numericalGenus_eq_sum_aperyElem_mul_div`,
  `Papers.arxiv_2312_06096.numericalGenus_cast_rat_eq_aperyElem_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_06096

open AddSubmonoid

section Quotient

/-- The quotient `S / p = {x ∈ ℕ | p * x ∈ S}` of an additive submonoid `S ≤ ℕ` by `p : ℕ`,
realized via `AddSubmonoid.comap (AddMonoidHom.mulLeft p)`. -/
def numericalQuotient (S : AddSubmonoid ℕ) (p : ℕ) : AddSubmonoid ℕ :=
  S.comap (AddMonoidHom.mulLeft p)

/-- Definitional unfolding of `numericalQuotient`. -/
theorem numericalQuotient_def (S : AddSubmonoid ℕ) (p : ℕ) :
    numericalQuotient S p = S.comap (AddMonoidHom.mulLeft p) := by
  rfl

/-- Membership characterization for `numericalQuotient`. -/
@[simp, grind =]
theorem mem_numericalQuotient_iff {S : AddSubmonoid ℕ} {p x : ℕ} :
    x ∈ numericalQuotient S p ↔ p * x ∈ S := by
  rw [numericalQuotient_def]
  rfl

/-- The quotient by `0` is `⊤ : AddSubmonoid ℕ`. -/
@[simp, grind =]
theorem numericalQuotient_zero (S : AddSubmonoid ℕ) : numericalQuotient S 0 = ⊤ := by
  ext x
  simp [S.zero_mem]

/-- The quotient by `1` is `S` itself. -/
@[simp, grind =]
theorem numericalQuotient_one (S : AddSubmonoid ℕ) : numericalQuotient S 1 = S := by
  ext x
  simp

/-- Every quotient of `⊤ : AddSubmonoid ℕ` is `⊤`. -/
@[simp, grind =]
theorem numericalQuotient_top (p : ℕ) : numericalQuotient ⊤ p = ⊤ := by
  ext x
  simp

/-- Every element of `S` lies in `numericalQuotient S p`. -/
theorem le_numericalQuotient (S : AddSubmonoid ℕ) (p : ℕ) : S ≤ numericalQuotient S p :=
  fun x hx ↦ by
    rw [mem_numericalQuotient_iff]
    simpa [smul_eq_mul] using S.nsmul_mem hx p

/-- The quotient of a numerical semigroup `S` by any `p : ℕ` is a numerical semigroup. -/
theorem isNumericalSemigroup_numericalQuotient {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (p : ℕ) :
    (numericalQuotient S p).IsNumericalSemigroup := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · rw [isNumericalSemigroup_iff_exists_bound] at hS ⊢
    obtain ⟨c, hc⟩ := hS
    refine ⟨c, fun n hn ↦ ?_⟩
    rw [mem_numericalQuotient_iff]
    exact hc (p * n) (le_trans hn (Nat.le_mul_of_pos_left n hp))

/-- The quotient `numericalQuotient S p` equals `⊤` if and only if `p ∈ S`. -/
theorem numericalQuotient_eq_top_iff (S : AddSubmonoid ℕ) (p : ℕ) :
    numericalQuotient S p = ⊤ ↔ p ∈ S := by
  constructor
  · intro htop
    have h1 : 1 ∈ numericalQuotient S p := htop ▸ trivial
    simpa [mem_numericalQuotient_iff] using h1
  · intro hpS
    refine top_unique fun n _ ↦ ?_
    rw [mem_numericalQuotient_iff, mul_comm]
    simpa [smul_eq_mul] using S.nsmul_mem hpS n

/-- **Rosales's two-generator quotient identity**: for `0 < p`, `p ∣ a`, and `a.Coprime b`,
`numericalQuotient (AddSubmonoid.closure {a, b}) p = AddSubmonoid.closure {a / p, b}`. -/
theorem numericalQuotient_closure_pair {a b p : ℕ} (hp : 0 < p) (hpa : p ∣ a)
    (hab : a.Coprime b) :
    numericalQuotient (AddSubmonoid.closure ({a, b} : Set ℕ)) p =
      AddSubmonoid.closure ({a / p, b} : Set ℕ) := by
  have hp_cop_b : p.Coprime b := hab.coprime_dvd_left hpa
  ext n
  rw [mem_numericalQuotient_iff, mem_closure_pair, mem_closure_pair]
  simp only [smul_eq_mul]
  constructor
  · rintro ⟨x, y, hxy⟩
    have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
    have hdvd_yb : p ∣ y * b := by
      have h1 : p ∣ p * n := dvd_mul_right p n
      have h2 : p ∣ x * a := dvd_mul_of_dvd_right hpa x
      rw [← hxy] at h1
      exact (Nat.dvd_add_right h2).mp h1
    have hdvd_y : p ∣ y := hp_cop_b.dvd_of_dvd_mul_right hdvd_yb
    obtain ⟨y', rfl⟩ := hdvd_y
    refine ⟨x, y', ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hp
    calc
      p * (x * (a / p) + y' * b) = x * (p * (a / p)) + (p * y') * b := by ring
      _ = x * a + (p * y') * b := by rw [hpa_eq]
      _ = p * n := hxy
  · rintro ⟨x, y, rfl⟩
    refine ⟨x, p * y, ?_⟩
    have hpa_eq : p * (a / p) = a := Nat.mul_div_cancel' hpa
    calc
      x * a + p * y * b = x * (p * (a / p)) + p * y * b := by rw [hpa_eq]
      _ = p * (x * (a / p) + y * b) := by ring

/-- Integer-valued **Sylvester Frobenius formula** for positive coprime `a, b` (valid including
`a = 1` or `b = 1`, where both sides equal `-1`). -/
theorem numericalFrobenius_closure_pair {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b) :
    (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius = (a : ℤ) * b - a - b := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt ha) with rfl | ha1
  · have htop : AddSubmonoid.closure ({1, b} : Set ℕ) = ⊤ :=
      top_unique fun n _ ↦ by
        simpa using nsmul_mem (subset_closure (by simp : 1 ∈ ({1, b} : Set ℕ))) n
    rw [htop, numericalFrobenius_top]
    omega
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hb) with rfl | hb1
  · have htop : AddSubmonoid.closure ({a, 1} : Set ℕ) = ⊤ :=
      top_unique fun n _ ↦ by
        simpa using nsmul_mem (subset_closure (by simp : 1 ∈ ({a, 1} : Set ℕ))) n
    rw [htop, numericalFrobenius_top]
    omega
  have hF := frobeniusNumber_iff.mp (frobeniusNumber_pair hab ha1 hb1)
  have hcast : (AddSubmonoid.closure ({a, b} : Set ℕ)).numericalFrobenius =
      ((a * b - a - b : ℕ) : ℤ) :=
    (numericalFrobenius_eq_natCast_iff _ _).mpr hF
  have hle : a + b ≤ a * b := Nat.add_le_mul ha1 hb1
  rw [hcast]
  omega

/-- Frobenius number of the quotient of a two-generator numerical semigroup `⟨a, b⟩` by a positive
divisor `p ∣ a`. -/
theorem numericalFrobenius_numericalQuotient_closure_pair {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hpa : p ∣ a) (hab : a.Coprime b) :
    (numericalQuotient (AddSubmonoid.closure ({a, b} : Set ℕ)) p).numericalFrobenius =
      ((a / p : ℕ) : ℤ) * b - (a / p : ℕ) - b := by
  rw [numericalQuotient_closure_pair hp hpa hab]
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  exact numericalFrobenius_closure_pair hap_pos hb (hab.coprime_dvd_left (Nat.div_dvd_of_dvd hpa))

/-- Genus of the quotient of a two-generator numerical semigroup `⟨a, b⟩` by a positive divisor
`p ∣ a`: `g(⟨a, b⟩ / p) = (a - p) * (b - 1) / (2 * p)`. -/
theorem numericalGenus_numericalQuotient_closure_pair {a b p : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hp : 0 < p) (hpa : p ∣ a) (hab : a.Coprime b) :
    (numericalQuotient (AddSubmonoid.closure ({a, b} : Set ℕ)) p).numericalGenus =
      (a - p) * (b - 1) / (2 * p) := by
  rw [numericalQuotient_closure_pair hp hpa hab]
  have hap_pos : 0 < a / p := Nat.div_pos (Nat.le_of_dvd ha hpa) hp
  rw [numericalGenus_closure_pair hap_pos hb (hab.coprime_dvd_left (Nat.div_dvd_of_dvd hpa))]
  obtain ⟨q, rfl⟩ := hpa
  have hq_pos : 0 < q := by
    by_contra hq0
    have hq : q = 0 := by omega
    subst hq
    simp at ha
  rw [Nat.mul_div_cancel_left q hp]
  have hsub : p * q - p = p * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]
  rw [hsub, mul_assoc, mul_comm 2 p, Nat.mul_div_mul_left _ _ hp]

end Quotient

section ProportionalModular

/-- The proportionally modular submonoid `S(a, b, c) = {x ∈ ℕ | (a * x) % b ≤ c * x}`. -/
def propModSemigroup (a b c : ℕ) : AddSubmonoid ℕ where
  carrier := {x : ℕ | (a * x) % b ≤ c * x}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (a * (x + y)) % b ≤ c * (x + y)
    rw [mul_add, mul_add, Nat.add_mod]
    exact le_trans (Nat.mod_le _ b) (Nat.add_le_add hx hy)

/-- Definitional unfolding of `propModSemigroup`. -/
theorem propModSemigroup_def (a b c : ℕ) :
    (propModSemigroup a b c : Set ℕ) = {x : ℕ | (a * x) % b ≤ c * x} := by
  rfl

/-- Membership characterization for `propModSemigroup`. -/
@[simp, grind =]
theorem mem_propModSemigroup_iff {a b c x : ℕ} :
    x ∈ propModSemigroup a b c ↔ (a * x) % b ≤ c * x := by
  rw [← SetLike.mem_coe, propModSemigroup_def]
  rfl

/-- Whenever `0 < b` and `0 < c`, `propModSemigroup a b c` is a numerical semigroup. -/
theorem isNumericalSemigroup_propModSemigroup {a b c : ℕ} (hb : 0 < b) (hc : 0 < c) :
    (propModSemigroup a b c).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_iff_exists_bound]
  refine ⟨b, fun n hn ↦ ?_⟩
  rw [mem_propModSemigroup_iff]
  have hlt : (a * n) % b < b := Nat.mod_lt _ hb
  have hle : b ≤ c * n := le_trans hn (Nat.le_mul_of_pos_left n hc)
  omega

end ProportionalModular

section AperyElement

/-- The minimal element `N_r = min {x ∈ S | x ≡ r [MOD a]}` of `S` in the residue class
`r [MOD a]`. -/
noncomputable def aperyElem (S : AddSubmonoid ℕ) (a r : ℕ) : ℕ :=
  sInf {x ∈ S | x ≡ r [MOD a]}

/-- Definitional unfolding of `aperyElem`. -/
theorem aperyElem_def (S : AddSubmonoid ℕ) (a r : ℕ) :
    aperyElem S a r = sInf {x ∈ S | x ≡ r [MOD a]} := by
  rfl

/-- The minimal Apéry element in residue class `0 [MOD a]` is `0`. -/
@[simp, grind =]
theorem aperyElem_zero_mod (S : AddSubmonoid ℕ) (a : ℕ) : aperyElem S a 0 = 0 := by
  rw [aperyElem_def]
  exact Nat.le_zero.mp (Nat.sInf_le ⟨S.zero_mem, rfl⟩)

/-- `aperyElem S a` depends only on `r % a`. -/
@[simp, grind =]
theorem aperyElem_mod (S : AddSubmonoid ℕ) (a r : ℕ) :
    aperyElem S a (r % a) = aperyElem S a r := by
  rw [aperyElem_def, aperyElem_def]
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq, Nat.ModEq, Nat.mod_mod]

/-- `aperyElem S a r` is the least element of `{x ∈ S | x ≡ r [MOD a]}` for any numerical
semigroup `S` and `0 < a`. -/
theorem isLeast_aperyElem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha_pos : 0 < a) (r : ℕ) :
    IsLeast {x ∈ S | x ≡ r [MOD a]} (aperyElem S a r) := by
  obtain ⟨w, hw⟩ := exists_isLeast_mem_modEq hS ha_pos r
  rwa [aperyElem_def, hw.csInf_eq]

/-- Uniqueness characterization of `aperyElem`: if `w` is least in `{x ∈ S | x ≡ r [MOD a]}`,
then `aperyElem S a r = w`. -/
theorem aperyElem_eq_of_isLeast {S : AddSubmonoid ℕ} {a r w : ℕ}
    (hw : IsLeast {x ∈ S | x ≡ r [MOD a]} w) :
    aperyElem S a r = w :=
  hw.csInf_eq

/-- Every `aperyElem S a r` lies in `S`. -/
theorem aperyElem_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha_pos : 0 < a) (r : ℕ) :
    aperyElem S a r ∈ S :=
  (isLeast_aperyElem hS ha_pos r).1.1

/-- `aperyElem S a r ≡ r [MOD a]`. -/
theorem aperyElem_modEq {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha_pos : 0 < a) (r : ℕ) :
    aperyElem S a r ≡ r [MOD a] :=
  (isLeast_aperyElem hS ha_pos r).1.2

/-- For `a ∈ S` with `0 < a`, every `aperyElem S a r` belongs to `S.aperySet a`. -/
theorem aperyElem_mem_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha : a ∈ S) (ha_pos : 0 < a) (r : ℕ) :
    aperyElem S a r ∈ S.aperySet a := by
  have hw := isLeast_aperyElem hS ha_pos r
  have hset : {t ∈ S | t ≡ aperyElem S a r [MOD a]} = {x ∈ S | x ≡ r [MOD a]} := by
    ext t
    simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.trans hw.1.2, fun h ↦ h.trans hw.1.2.symm⟩
  exact (mem_aperySet_iff_isLeast ha ha_pos).mpr (hset ▸ hw)

/-- If `w ∈ S.aperySet a` satisfies `w ≡ r [MOD a]`, then `w = aperyElem S a r`. -/
theorem eq_aperyElem_of_mem_aperySet {S : AddSubmonoid ℕ} {a r w : ℕ} (ha : a ∈ S)
    (ha_pos : 0 < a) (hw_ap : w ∈ S.aperySet a) (hw_mod : w ≡ r [MOD a]) :
    w = aperyElem S a r := by
  have hmin := (mem_aperySet_iff_isLeast ha ha_pos).mp hw_ap
  have hw_least : IsLeast {t ∈ S | t ≡ r [MOD a]} w :=
    ⟨⟨hw_ap.1, hw_mod⟩, fun t ⟨htS, htmod⟩ ↦ hmin.2 ⟨htS, htmod.trans hw_mod.symm⟩⟩
  exact (aperyElem_eq_of_isLeast hw_least).symm

/-- Enumeration of `S.aperySet a` by residue classes `0, …, a - 1`. -/
theorem aperySet_eq_image_aperyElem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a : ℕ}
    (ha : a ∈ S) (ha_pos : 0 < a) :
    S.aperySet a = (fun r ↦ aperyElem S a r) '' Set.Iio a := by
  ext w
  constructor
  · intro hw_ap
    refine ⟨w % a, Nat.mod_lt w ha_pos, ?_⟩
    exact (eq_aperyElem_of_mem_aperySet ha ha_pos hw_ap (Nat.mod_modEq w a).symm).symm
  · rintro ⟨r, _, rfl⟩
    exact aperyElem_mem_aperySet hS ha ha_pos r

/-- Coprime residue-class enumeration of `S.aperySet a`: for `a.Coprime d`,
`S.aperySet a = {aperyElem S a (d * r) | r < a}`. -/
theorem aperySet_eq_image_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    S.aperySet a = (fun r ↦ aperyElem S a (d * r)) '' Set.Iio a := by
  ext w
  constructor
  · intro hw_ap
    let inv := Nat.gcdA d a
    have hbez : (d : ℤ) * inv ≡ 1 [ZMOD a] := by
      have h := Nat.gcd_eq_gcd_ab d a
      rw [had.symm.gcd_eq_one, Nat.cast_one] at h
      rw [Int.modEq_iff_dvd]
      refine ⟨Nat.gcdB d a, ?_⟩
      linarith
    let r_int : ℤ := (w : ℤ) * inv % a
    have ha_z : (0 : ℤ) < a := Int.natCast_pos.mpr ha_pos
    let r : ℕ := r_int.toNat
    have hr_lt : r < a := by
      have hr0 : 0 ≤ r_int := Int.emod_nonneg _ ha_z.ne'
      have hr_lt_z : r_int < a := Int.emod_lt_of_pos _ ha_z
      omega
    have hmod_z : ((d * r : ℕ) : ℤ) ≡ (w : ℤ) [ZMOD a] := by
      calc
        ((d * r : ℕ) : ℤ) = (d : ℤ) * r_int := by
          rw [Nat.cast_mul, Int.toNat_of_nonneg (Int.emod_nonneg _ ha_z.ne')]
        _ ≡ (d : ℤ) * ((w : ℤ) * inv) [ZMOD a] :=
          Int.ModEq.mul_left _ (Int.mod_modEq _ _)
        _ = (w : ℤ) * ((d : ℤ) * inv) := by ring
        _ ≡ (w : ℤ) * 1 [ZMOD a] := Int.ModEq.mul_left _ hbez
        _ = (w : ℤ) := mul_one _
    have hmod : w ≡ d * r [MOD a] := Int.natCast_modEq_iff.mp hmod_z.symm
    refine ⟨r, hr_lt, ?_⟩
    exact (eq_aperyElem_of_mem_aperySet ha ha_pos hw_ap hmod).symm
  · rintro ⟨r, _, rfl⟩
    exact aperyElem_mem_aperySet hS ha ha_pos (d * r)

/-- For `a.Coprime d`, `r ↦ aperyElem S a (d * r)` is injective on `Finset.range a`. -/
theorem injOn_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {a d : ℕ}
    (ha_pos : 0 < a) (had : a.Coprime d) :
    Set.InjOn (fun r ↦ aperyElem S a (d * r)) (Finset.range a) := by
  intro r₁ hr₁ r₂ hr₂ heq
  rw [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
  dsimp only at heq
  have h1 := aperyElem_modEq hS ha_pos (d * r₁)
  have h2 := aperyElem_modEq hS ha_pos (d * r₂)
  rw [heq] at h1
  have hmul : d * r₁ ≡ d * r₂ [MOD a] := h1.symm.trans h2
  have hmod : r₁ ≡ r₂ [MOD a] := Nat.ModEq.cancel_left_of_coprime had hmul
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hr₁, Nat.mod_eq_of_lt hr₂] at hmod

/-- The Finset `(hS.finite_aperySet a).toFinset` equals
`(Finset.range a).image (fun r ↦ aperyElem S a (d * r))`. -/
theorem toFinset_aperySet_eq_image_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    (hS.finite_aperySet a).toFinset =
      (Finset.range a).image (fun r ↦ aperyElem S a (d * r)) := by
  ext w
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Finset.mem_range]
  rw [aperySet_eq_image_aperyElem_mul hS ha ha_pos had]
  rfl

/-- **Selmer–Brauer–Shockley Frobenius formula** via coprime residue classes: for `a ∈ S`,
`0 < a`, and `a.Coprime d`,
`S.numericalFrobenius = ((Finset.range a).sup (fun r ↦ aperyElem S a (d * r)) : ℤ) - a`. -/
theorem numericalFrobenius_eq_sup_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    S.numericalFrobenius =
      (((Finset.range a).sup (fun r ↦ aperyElem S a (d * r)) : ℕ) : ℤ) - a := by
  rw [numericalFrobenius_eq_max'_aperySet_sub hS ha ha_pos]
  congr 2
  have hfin : (hS.finite_aperySet a).toFinset =
      (Finset.range a).image (fun r ↦ aperyElem S a (d * r)) :=
    toFinset_aperySet_eq_image_aperyElem_mul hS ha ha_pos had
  have hne_im : ((Finset.range a).image (fun r ↦ aperyElem S a (d * r))).Nonempty :=
    ⟨aperyElem S a (d * 0), Finset.mem_image_of_mem _ (Finset.mem_range.mpr ha_pos)⟩
  have hmax : (hS.finite_aperySet a).toFinset.max' ⟨0, by simp [zero_mem_aperySet S ha_pos]⟩ =
      ((Finset.range a).image (fun r ↦ aperyElem S a (d * r))).max' hne_im := by
    congr 1
  rw [hmax, Finset.max'_eq_sup', Finset.sup'_image]
  exact (Finset.sup'_eq_sup ⟨0, Finset.mem_range.mpr ha_pos⟩
    (fun r ↦ aperyElem S a (d * r)))

/-- Sum of Apéry-set elements expressed over coprime residue classes `r ∈ Finset.range a`. -/
theorem sum_aperySet_eq_sum_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    ∑ w ∈ (hS.finite_aperySet a).toFinset, w =
      ∑ r ∈ Finset.range a, aperyElem S a (d * r) := by
  rw [toFinset_aperySet_eq_image_aperyElem_mul hS ha ha_pos had]
  exact Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq ↦
    injOn_aperyElem_mul hS ha_pos had hr₁ hr₂ heq)

/-- **Selmer's floor-division genus formula** via coprime residue classes: for `a ∈ S`, `0 < a`,
and `a.Coprime d`, `S.numericalGenus = ∑ r ∈ Finset.range a, aperyElem S a (d * r) / a`. -/
theorem numericalGenus_eq_sum_aperyElem_mul_div {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    S.numericalGenus = ∑ r ∈ Finset.range a, aperyElem S a (d * r) / a := by
  rw [numericalGenus_eq_sum_aperySet_div hS ha ha_pos,
    toFinset_aperySet_eq_image_aperyElem_mul hS ha ha_pos had]
  exact Finset.sum_image (fun r₁ hr₁ r₂ hr₂ heq ↦
    injOn_aperyElem_mul hS ha_pos had hr₁ hr₂ heq)

/-- Rational **Selmer's genus formula** via coprime residue classes: for `a ∈ S`, `0 < a`,
and `a.Coprime d`,
`(S.numericalGenus : ℚ) = (∑ r ∈ Finset.Ico 1 a, (aperyElem S a (d * r) : ℚ)) / a - (a - 1) / 2`.
-/
theorem numericalGenus_cast_rat_eq_aperyElem_mul {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {a d : ℕ} (ha : a ∈ S) (ha_pos : 0 < a) (had : a.Coprime d) :
    (S.numericalGenus : ℚ) =
      (∑ r ∈ Finset.Ico 1 a, (aperyElem S a (d * r) : ℚ)) / (a : ℚ) - ((a : ℚ) - 1) / 2 := by
  rw [numericalGenus_cast_rat_eq hS ha ha_pos]
  have hsum : ∑ w ∈ (hS.finite_aperySet a).toFinset, (w : ℚ) =
      ∑ r ∈ Finset.range a, (aperyElem S a (d * r) : ℚ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_aperySet_eq_sum_aperyElem_mul hS ha ha_pos had]
  have hsplit : ∑ r ∈ Finset.range a, (aperyElem S a (d * r) : ℚ) =
      ∑ r ∈ Finset.Ico 1 a, (aperyElem S a (d * r) : ℚ) := by
    rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot ha_pos]
    simp
  rw [hsum, hsplit]

end AperyElement

section Witnesses

/-- Positive witness: `⟨4, 5⟩ / 2 = ⟨2, 5⟩` with Frobenius number `3` and genus `2`. -/
example :
    numericalQuotient (AddSubmonoid.closure ({4, 5} : Set ℕ)) 2 =
        AddSubmonoid.closure ({2, 5} : Set ℕ) ∧
      (numericalQuotient (AddSubmonoid.closure ({4, 5} : Set ℕ)) 2).numericalFrobenius = 3 ∧
      (numericalQuotient (AddSubmonoid.closure ({4, 5} : Set ℕ)) 2).numericalGenus = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using numericalQuotient_closure_pair (a := 4) (b := 5) (p := 2)
      (by decide) (by decide) (by decide)
  · simpa using numericalFrobenius_numericalQuotient_closure_pair (a := 4) (b := 5) (p := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · simpa using numericalGenus_numericalQuotient_closure_pair (a := 4) (b := 5) (p := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Positive witness: `⟨3, 5⟩ / 3 = ⊤` since `3 ∈ ⟨3, 5⟩`. -/
example : numericalQuotient (AddSubmonoid.closure ({3, 5} : Set ℕ)) 3 = ⊤ :=
  (numericalQuotient_eq_top_iff _ 3).mpr (subset_closure (by simp))

/-- Negative witness: `⟨3, 5⟩ / 4 ≠ ⊤` because `4 ∉ ⟨3, 5⟩`. -/
example : numericalQuotient (AddSubmonoid.closure ({3, 5} : Set ℕ)) 4 ≠ ⊤ := by
  rw [ne_eq, numericalQuotient_eq_top_iff, mem_closure_pair]
  rintro ⟨a, b, h⟩
  simp only [smul_eq_mul] at h
  omega

end Witnesses

end Papers.arxiv_2312_06096
