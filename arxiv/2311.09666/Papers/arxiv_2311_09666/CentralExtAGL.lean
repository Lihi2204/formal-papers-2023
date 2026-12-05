module

public import PaperLib.GroupTheory.SpecificGroups.Affine
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.Abelianization.Defs
public import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic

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
# Central Extensions of $\mathrm{AGL}(1, q)$ and Elementary Arithmetic Lemmas

This module proves the group-theoretic structure theorem for central extensions of the
one-dimensional affine group $\mathrm{AGL}(1, q)$ over a finite field $\mathbb{F}_q$ ($q = p^k$),
together with the elementary arithmetic lemmas used in the classification and symmetry analysis of
orientably-regular embeddings of complete multigraphs $K_q^{(t)}$.

Instead of appealing to external Schur-multiplier cohomology, the vanishing (for $q \ne 4$) and
order-at-most-$2$ bound (for $q = 4$) on the central commutator intersection $G' \cap N$ are proved
directly via an elementary theorem on scale-invariant alternating biadditive maps on finite fields.

## Main declarations

- `Papers.arxiv_2311_09666.alternating_scaleInvariant_eq_zero`: every scale-invariant alternating
  biadditive map on a finite field of cardinality $\ne 4$ vanishes identically.
- `Papers.arxiv_2311_09666.alternating_scaleInvariant_card_four`: every scale-invariant
  alternating biadditive map on a finite field of cardinality $4$ takes values in $\{0, a\}$ for
  some element $a$ of order dividing $2$.
- `Papers.arxiv_2311_09666.card_eq_of_centralExtAGL`: finiteness and order formula
  $|G| = q(q - 1)s$ for a central extension $G$ of $\mathrm{AGL}(1, q)$ by
  $N = \langle y^{q-1} \rangle$ where $\mathrm{ord}(y) = (q - 1)s$ ($s \ge 1$).
- `Papers.arxiv_2311_09666.prop_Schur_q_eq_four`: for $q = 4$, $|G' \cap N| \le 2$.
- `Papers.arxiv_2311_09666.prop_Schur_ne_two_four`: for $q \notin \{2, 4\}$, $G' \cap N = 1$,
  $G' \cap \langle y \rangle = 1$, $G' \cong (\mathbb{F}_q, +) \cong C_p^k$, $|G'| = q$, and
  $G = G' \cdot \langle y \rangle$ is a complementary factorization.
- `Papers.arxiv_2311_09666.abelianizationMulEquivZPowers`,
  `Papers.arxiv_2311_09666.abelianizationMulEquivZPowers_of_y`,
  `Papers.arxiv_2311_09666.orderOf_abelianization_of_y`: explicit isomorphism
  $G^{\mathrm{ab}} \simeq^* \langle y \rangle$ for $q \notin \{2, 4\}$.
- `Papers.arxiv_2311_09666.commutator_eq_bot_of_q_eq_two` and
  `Papers.arxiv_2311_09666.erratum_prop_Schur_q_eq_two`: for $q = 2$, $G$ is abelian ($G' = 1$),
  witnessing the $q \ne 2$ side condition omitted from Proposition 1.
- `Papers.arxiv_2311_09666.exists_coprime_add_mul`: elementary arithmetic lift finding
  $\tau < t$ with $\gcd(j + d\tau, dt) = 1$ whenever $\gcd(j, d) = 1$.
- `Papers.arxiv_2311_09666.card_sq_eq_one_zmod`: exact count $2^{r+s}$ of solutions to
  $f^2 \equiv 1 \pmod t$ in $\mathbb{Z}/t\mathbb{Z}$.

## Source correspondence

- `arXiv:2311.09666` (`main.tex`), Section 5, Proposition 1:
  `prop_Schur_q_eq_four`, `prop_Schur_ne_two_four`, `abelianizationMulEquivZPowers`.
- `arXiv:2311.09666` (`main.tex`), Section 6 (`q = 2` dipole count): `card_sq_eq_one_zmod`.
- `arXiv:2311.09666` (`main.tex`), Section 7 (coprime rotational-power lift for `\label{prop:Wil}`):
  `exists_coprime_add_mul`.

## Formalization Notes

- In Proposition 1, the statement asserts $G' \cong C_p^k$ for all $q \ne 4$,
  which omits the restriction $q \ne 2$. When $q = 2$, $\mathrm{AGL}(1, 2) \cong C_2$ is abelian
  and every central extension $G$ is abelian, so $G' = 1 \not\cong C_2$
  (`commutator_eq_bot_of_q_eq_two`, `erratum_prop_Schur_q_eq_two`). The repaired statement
  (`prop_Schur_ne_two_four`) assumes $q \ne 2$ and $q \ne 4$.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2311_09666

/-! ### Section 1: Scale-invariant alternating biadditive maps on finite fields -/

section AlternatingBilinear

private lemma alt_zero_left {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z) (y : F) : β 0 y = 0 := by
  have h := hadd₁ 0 0 y
  rw [zero_add] at h
  exact left_eq_add.mp h

private lemma alt_zero_right {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z) (x : F) : β x 0 = 0 := by
  have h := hadd₂ x 0 0
  rw [zero_add] at h
  exact left_eq_add.mp h

private lemma alt_symm {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0) (x y : F) : β x y = -β y x := by
  have h := halt (x + y)
  rw [hadd₁, hadd₂, hadd₂, halt, halt, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma alt_scale_nz {F A : Type*} [Field F] {β : F → F → A}
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    {c : F} (hc : c ≠ 0) (x y : F) : β (c * x) (c * y) = β x y := by
  simpa using hscale (Units.mk0 c hc) x y

private lemma alt_eq_one_right {F A : Type*} [Field F] {β : F → F → A}
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    {x : F} (hx : x ≠ 0) (y : F) : β x y = β 1 (x⁻¹ * y) := by
  have h := alt_scale_nz hscale hx 1 (x⁻¹ * y)
  rwa [mul_one, mul_inv_cancel_left₀ hx] at h

private lemma alt_one_inv {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    {x : F} (hx : x ≠ 0) : β 1 x⁻¹ = -β 1 x := by
  have h := alt_scale_nz hscale hx 1 x⁻¹
  rw [mul_one, mul_inv_cancel₀ hx] at h
  rw [← h, alt_symm hadd₁ hadd₂ halt]

private lemma alt_one_sq_div {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    {u s : F} (hu : u ≠ 0) (hs : s ≠ 0) (hus : u ≠ s) :
    β 1 (u ^ 2 / s) = β 1 u - β 1 s := by
  set v : F := s - u
  have hv : v ≠ 0 := sub_ne_zero.mpr hus.symm
  have huv : u + v = s := add_sub_cancel u s
  have hc : u * v / s ≠ 0 := div_ne_zero (mul_ne_zero hu hv) hs
  have hprod : u * v / s * (u⁻¹ + v⁻¹) = 1 := by
    have hsum : u⁻¹ + v⁻¹ = s / (u * v) := by field_simp [hu, hv]; rw [add_comm, huv]
    rw [hsum]; field_simp [hu, hv, hs]
  have hL : β (u⁻¹ + v⁻¹) 1 = β 1 (u * v / s) := by
    have h := alt_scale_nz hscale hc (u⁻¹ + v⁻¹) 1
    rw [hprod, mul_one] at h; exact h.symm
  have hR : β (u⁻¹ + v⁻¹) 1 = β 1 s := by
    rw [hadd₁, alt_symm hadd₁ hadd₂ halt u⁻¹ 1, alt_symm hadd₁ hadd₂ halt v⁻¹ 1,
      alt_one_inv hadd₁ hadd₂ halt hscale hu, alt_one_inv hadd₁ hadd₂ halt hscale hv,
      neg_neg, neg_neg, ← hadd₂, huv]
  have hsub : ∀ a b : F, β 1 (a - b) = β 1 a - β 1 b := fun a b ↦
    eq_sub_of_add_eq (by rw [← hadd₂, sub_add_cancel])
  have hfrac : u * v / s = u - u ^ 2 / s := by simp only [v]; field_simp [hs]
  have heq : β 1 u - β 1 (u ^ 2 / s) = β 1 s := by rw [← hsub, ← hfrac, ← hL, hR]
  exact eq_sub_of_add_eq' (eq_add_of_sub_eq heq).symm

private lemma alt_one_sq {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    (u : F) : β 1 (u ^ 2) = β 1 u := by
  by_cases hu0 : u = 0
  · simp [hu0]
  by_cases hu1 : u = 1
  · simp [hu1]
  have h := alt_one_sq_div hadd₁ hadd₂ halt hscale hu0 one_ne_zero hu1
  rwa [div_one, halt 1, sub_zero] at h

private lemma alt_one_mul {F A : Type*} [Field F] [AddCommGroup A] {β : F → F → A}
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 * b ≠ 1) :
    β 1 (a * b) = β 1 a + β 1 b := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hne : b ≠ (a ^ 2)⁻¹ := fun h ↦ hab (by rw [h, mul_inv_cancel₀ ha2])
  have h := alt_one_sq_div hadd₁ hadd₂ halt hscale hb (inv_ne_zero ha2) hne
  rwa [div_inv_eq_mul, ← mul_pow, mul_comm b a, alt_one_sq hadd₁ hadd₂ halt hscale,
    alt_one_inv hadd₁ hadd₂ halt hscale ha2, sub_neg_eq_add,
    alt_one_sq hadd₁ hadd₂ halt hscale, add_comm] at h

/-- Every scale-invariant alternating biadditive map on a finite field of cardinality different
from `4` vanishes identically. -/
theorem alternating_scaleInvariant_eq_zero
    {F A : Type*} [Field F] [Fintype F] [AddCommGroup A]
    (β : F → F → A)
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    (hcard : Fintype.card F ≠ 4) :
    ∀ x y : F, β x y = 0 := by
  classical
  have hf : ∀ x : F, β 1 x = 0 := by
    have hge2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
    by_cases h5 : 5 ≤ Fintype.card F
    · intro x
      by_cases hx : x = 0
      · rw [hx, alt_zero_right hadd₂]
      let S : Finset F := {0, (x ^ 2)⁻¹, x ^ 3, x ^ 2}
      have hScard : S.card < (Finset.univ : Finset F).card := by
        have hle : S.card ≤ 4 := (Finset.card_insert_le _ _).trans <|
          Nat.add_le_add_right ((Finset.card_insert_le _ _).trans <|
            Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1) 1
        rw [Finset.card_univ]; omega
      obtain ⟨s, -, hsS⟩ := Finset.exists_mem_notMem_of_card_lt_card hScard
      simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hsS
      rcases hsS with ⟨hs0, hs1, hs2, hs3⟩
      have h1 : β 1 (x ^ 2) = β 1 s + β 1 (s⁻¹ * x ^ 2) := by
        have hc : s ^ 2 * (s⁻¹ * x ^ 2) ≠ 1 := fun heq ↦ hs1 <| eq_inv_of_mul_eq_one_left <| by
          have : s ^ 2 * (s⁻¹ * x ^ 2) = s * x ^ 2 := by field_simp [hs0]
          rwa [← this]
        have h := alt_one_mul hadd₁ hadd₂ halt hscale hs0 (mul_ne_zero (inv_ne_zero hs0)
          (pow_ne_zero 2 hx)) hc
        rwa [mul_inv_cancel_left₀ hs0] at h
      have h2 : β 1 (s⁻¹ * x ^ 2) = β 1 x + β 1 (s⁻¹ * x) := by
        have hc : x ^ 2 * (s⁻¹ * x) ≠ 1 := fun heq ↦ hs2 <| Eq.symm <| by
          have : x ^ 3 * s⁻¹ = 1 := by linear_combination heq
          calc x ^ 3 = x ^ 3 * s⁻¹ * s := by field_simp [hs0]
            _ = s := by rw [this, one_mul]
        have h := alt_one_mul hadd₁ hadd₂ halt hscale hx (mul_ne_zero (inv_ne_zero hs0) hx) hc
        rwa [show x * (s⁻¹ * x) = s⁻¹ * x ^ 2 by ring] at h
      have h3 : β 1 (s⁻¹ * x) = β 1 x - β 1 s := by
        have hc : x ^ 2 * s⁻¹ ≠ 1 := fun heq ↦ hs3 <| by
          calc s = x ^ 2 * s⁻¹ * s := by rw [heq, one_mul]
            _ = x ^ 2 := inv_mul_cancel_right₀ hs0 (x ^ 2)
        have h := alt_one_mul hadd₁ hadd₂ halt hscale hx (inv_ne_zero hs0) hc
        rwa [mul_comm, alt_one_inv hadd₁ hadd₂ halt hscale hs0, ← sub_eq_add_neg] at h
      have htot : β 1 x = β 1 x + β 1 x := by
        calc β 1 x = β 1 (x ^ 2) := (alt_one_sq hadd₁ hadd₂ halt hscale x).symm
          _ = β 1 s + (β 1 x + (β 1 x - β 1 s)) := by rw [h1, h2, h3]
          _ = β 1 x + β 1 x := by abel
      exact left_eq_add.mp htot
    · rcases (by omega : Fintype.card F = 2 ∨ Fintype.card F = 3) with h2 | h3
      · intro x
        have hxS : x ∈ ({0, 1} : Finset F) :=
          (Finset.eq_univ_of_card _ (by rw [h2, Finset.card_pair zero_ne_one])) ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl
        · exact alt_zero_right hadd₂ 1
        · exact halt 1
      · intro x
        have h11_0 : (1 : F) + 1 ≠ 0 := fun h0 ↦ by
          have hd : addOrderOf (1 : F) ∣ Nat.gcd 2 3 := Nat.dvd_gcd
            (addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h0))
            (h3 ▸ addOrderOf_dvd_card (x := (1 : F)))
          have h1 := addOrderOf_nsmul_eq_zero (1 : F)
          rw [Nat.eq_one_of_dvd_one hd, one_nsmul] at h1
          exact one_ne_zero h1
        have h11_1 : (1 : F) + 1 ≠ 1 := fun h ↦ one_ne_zero (by linear_combination h)
        have hSc : ({0, 1, 1 + 1} : Finset F).card = Fintype.card F := by
          rw [h3, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm h11_1)]
          simp [zero_ne_one, Ne.symm h11_0]
        have hxS : x ∈ ({0, 1, 1 + 1} : Finset F) :=
          (Finset.eq_univ_of_card _ hSc) ▸ Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxS
        rcases hxS with rfl | rfl | rfl
        · exact alt_zero_right hadd₂ 1
        · exact halt 1
        · rw [hadd₂, halt 1, add_zero]
  intro x y
  by_cases hx : x = 0
  · rw [hx, alt_zero_left hadd₁]
  · rw [alt_eq_one_right hscale hx, hf]

/-- On a finite field of cardinality `4`, every scale-invariant alternating biadditive map takes
values in `{0, a}` for some element `a` satisfying `a + a = 0`. -/
theorem alternating_scaleInvariant_card_four
    {F A : Type*} [Field F] [Fintype F] [AddCommGroup A]
    (β : F → F → A)
    (hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z)
    (hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z)
    (halt : ∀ x, β x x = 0)
    (hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y)
    (hcard : Fintype.card F = 4) :
    ∃ a : A, a + a = 0 ∧ ∀ x y : F, β x y = 0 ∨ β x y = a := by
  classical
  have h11 : (1 : F) + 1 = 0 := by
    have hd4 : addOrderOf (1 : F) ∣ 4 := hcard ▸ addOrderOf_dvd_card (x := (1 : F))
    have hne1 : addOrderOf (1 : F) ≠ 1 := fun h ↦ by
      have h0 := addOrderOf_nsmul_eq_zero (1 : F); rw [h, one_nsmul] at h0; exact one_ne_zero h0
    have hne4 : addOrderOf (1 : F) ≠ 4 := fun h4 ↦ by
      have h2ne : (2 : F) ≠ 0 := fun h2 ↦ by
        have h2' : 2 • (1 : F) = 0 := by simpa [nsmul_eq_mul] using h2
        have hd := addOrderOf_dvd_of_nsmul_eq_zero h2'
        rw [h4] at hd; omega
      have h4z : (4 : F) = 0 := by
        have h := addOrderOf_nsmul_eq_zero (1 : F); rw [h4, nsmul_eq_mul, mul_one] at h
        exact_mod_cast h
      exact h2ne (mul_self_eq_zero.mp (by linear_combination h4z))
    have hpos : 0 < addOrderOf (1 : F) := Nat.pos_of_dvd_of_pos hd4 (by omega)
    have hle : addOrderOf (1 : F) ≤ 4 := Nat.le_of_dvd (by omega) hd4
    have hord2 : addOrderOf (1 : F) = 2 := by interval_cases h : addOrderOf (1 : F) <;> simp_all
    have h := addOrderOf_nsmul_eq_zero (1 : F); rwa [hord2, two_nsmul] at h
  obtain ⟨ω, -, hω⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({0, 1} : Finset F).card < (Finset.univ : Finset F).card by
      rw [Finset.card_pair zero_ne_one, Finset.card_univ, hcard]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω
  rcases hω with ⟨hω0, hω1⟩
  have h1ω0 : (1 : F) + ω ≠ 0 := fun h ↦ hω1 (by linear_combination h - h11)
  have h1ω1 : (1 : F) + ω ≠ 1 := fun h ↦ hω0 (by linear_combination h)
  have h1ωω : (1 : F) + ω ≠ ω := fun h ↦ one_ne_zero (by linear_combination h)
  let S : Finset F := {0, 1, ω, 1 + ω}
  have hSu : S = Finset.univ := Finset.eq_univ_of_card S <| by
    rw [hcard, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair (Ne.symm h1ωω)]
    · simp [Ne.symm hω1, Ne.symm h1ω1]
    · simp [zero_ne_one, Ne.symm hω0, Ne.symm h1ω0]
  refine ⟨β 1 ω, by rw [← hadd₁, h11, alt_zero_left hadd₁], fun x y ↦ ?_⟩
  by_cases hx : x = 0
  · left; rw [hx, alt_zero_left hadd₁]
  · rw [alt_eq_one_right hscale hx]
    have hz : x⁻¹ * y ∈ S := hSu ▸ Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h
    · left; rw [h, alt_zero_right hadd₂]
    · left; rw [h, halt 1]
    · right; rw [h]
    · right; rw [h, hadd₂, halt 1, zero_add]

end AlternatingBilinear

/-! ### Section 2: Central extensions of `AGL(1, q)` (Proposition 1 and Erratum 1) -/

section CentralExtensions

private lemma prime_pow_ge_two {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) : 2 ≤ p ^ k :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

private lemma coprime_prime_pow_sub_one {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k) :
    Nat.Coprime (p ^ k - 1) p := by
  have hp : p.Prime := Fact.out
  have hge := prime_pow_ge_two (p := p) hk
  rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
  intro hdvd
  have h1 : p ∣ p ^ k - (p ^ k - 1) := Nat.dvd_sub (dvd_pow_self p (by omega)) hdvd
  rw [Nat.sub_sub_self (by omega)] at h1
  exact hp.not_dvd_one h1

private lemma commutatorElement_mul_left_of_center {G : Type*} [Group G] {a b c : G}
    (hbc : ⁅b, c⁆ ∈ Subgroup.center G) : ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆ := by
  have hcomm : a * ⁅b, c⁆ = ⁅b, c⁆ * a := Subgroup.mem_center_iff.mp hbc a
  have h2 : ⁅b, c⁆ * (a * c * a⁻¹ * c⁻¹) = (a * c * a⁻¹ * c⁻¹) * ⁅b, c⁆ :=
    (Subgroup.mem_center_iff.mp hbc (a * c * a⁻¹ * c⁻¹)).symm
  calc ⁅a * b, c⁆ = a * ⁅b, c⁆ * c * a⁻¹ * c⁻¹ := by simp only [commutatorElement_def]; group
    _ = ⁅b, c⁆ * (a * c * a⁻¹ * c⁻¹) := by rw [hcomm]; group
    _ = ⁅a, c⁆ * ⁅b, c⁆ := h2

private lemma commutatorElement_mul_right_of_center {G : Type*} [Group G] {a b c : G}
    (hac : ⁅a, c⁆ ∈ Subgroup.center G) : ⁅a, b * c⁆ = ⁅a, b⁆ * ⁅a, c⁆ := by
  have hcomm : b * ⁅a, c⁆ * b⁻¹ = ⁅a, c⁆ := by
    rw [Subgroup.mem_center_iff.mp hac b, mul_inv_cancel_right]
  calc ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) := by simp only [commutatorElement_def]; group
    _ = ⁅a, b⁆ * ⁅a, c⁆ := by rw [hcomm]

private lemma commutatorElement_conj_of_center {G : Type*} [Group G] {g a b : G}
    (hab : ⁅a, b⁆ ∈ Subgroup.center G) : ⁅g * a * g⁻¹, g * b * g⁻¹⁆ = ⁅a, b⁆ := by
  have hconj : ⁅g * a * g⁻¹, g * b * g⁻¹⁆ = g * ⁅a, b⁆ * g⁻¹ := by
    simp only [commutatorElement_def]; group
  rw [hconj, Subgroup.mem_center_iff.mp hab g, mul_inv_cancel_right]

private lemma central_commutator_preimage_le_ker
    {G : Type*} [Group G] {F : Type*} [Field F]
    {N : Subgroup G} [N.Normal] (e : (G ⧸ N) ≃* TauCeti.AffineGroup F) :
    let π := e.toMonoidHom.comp (QuotientGroup.mk' N)
    let P := (TauCeti.affineTranslationSubgroup F).comap π
    ⁅P, P⁆ ≤ N := by
  intro π P
  rw [Subgroup.commutator_le]
  intro a ha b hb
  have hker : ⁅a, b⁆ ∈ π.ker := by
    rw [MonoidHom.mem_ker, map_commutatorElement]
    have ha' := (TauCeti.mem_affineTranslationSubgroup_iff (π a)).mp ha
    have hb' := (TauCeti.mem_affineTranslationSubgroup_iff (π b)).mp hb
    exact SemidirectProduct.ext (Multiplicative.toAdd.injective (by
      rw [TauCeti.AffineGroup.commutatorElement_left_toAdd_of_commRing, ha', hb']; simp))
      (by rw [TauCeti.AffineGroup.commutatorElement_right, ha', hb']; simp)
  simpa [π] using hker

private lemma central_commutator_preimage_dichotomy
    {G : Type*} [Group G] {F : Type*} [Field F] [Fintype F]
    {N : Subgroup G} [N.Normal] (hN_center : N ≤ Subgroup.center G)
    (e : (G ⧸ N) ≃* TauCeti.AffineGroup F) :
    let π := e.toMonoidHom.comp (QuotientGroup.mk' N)
    let P := (TauCeti.affineTranslationSubgroup F).comap π
    (Fintype.card F ≠ 4 → ⁅P, P⁆ = ⊥) ∧ (Fintype.card F = 4 → Nat.card ↥⁅P, P⁆ ≤ 2) := by
  classical
  intro π P
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hπ_ker : π.ker = N := by ext g; simp [π]
  have hPP_le : ⁅P, P⁆ ≤ N := central_commutator_preimage_le_ker e
  let _ : CommGroup N :=
    { mul_comm := fun x y ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hN_center y.2) x.1) }
  have hlift : ∀ x : F, ∃ g : G, g ∈ P ∧ (π g).left.toAdd = x := fun x ↦ by
    obtain ⟨g, hg⟩ := hπ_surj (SemidirectProduct.inl (Multiplicative.ofAdd x))
    exact ⟨g, by change π g ∈ TauCeti.affineTranslationSubgroup F; rw [hg]; simp, by simp [hg]⟩
  let lift : F → G := fun x ↦ (hlift x).choose
  have hlift_mem : ∀ x, lift x ∈ P := fun x ↦ (hlift x).choose_spec.1
  have hlift_val : ∀ x, (π (lift x)).left.toAdd = x := fun x ↦ (hlift x).choose_spec.2
  have hcomm_mem : ∀ {a b : G}, a ∈ P → b ∈ P → ⁅a, b⁆ ∈ N := fun ha hb ↦
    hPP_le (Subgroup.commutator_mem_commutator ha hb)
  have hcomm_eq : ∀ {a₁ a₂ b₁ b₂ : G}, a₁ ∈ P → a₂ ∈ P → b₁ ∈ P → b₂ ∈ P →
      (π a₁).left.toAdd = (π a₂).left.toAdd → (π b₁).left.toAdd = (π b₂).left.toAdd →
      ⁅a₁, b₁⁆ = ⁅a₂, b₂⁆ := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ ha_eq hb_eq
    have mkDiff : ∀ {u v : G}, u ∈ P → v ∈ P → (π u).left.toAdd = (π v).left.toAdd →
        u⁻¹ * v ∈ N := fun hu hv huv ↦ by
      rw [← hπ_ker, MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
      exact SemidirectProduct.ext (Multiplicative.toAdd.injective huv)
        ((TauCeti.mem_affineTranslationSubgroup_iff _).mp hu |>.trans
          ((TauCeti.mem_affineTranslationSubgroup_iff _).mp hv).symm)
    have ha_diff : a₁⁻¹ * a₂ ∈ N := mkDiff ha₁ ha₂ ha_eq
    have hb_diff : b₁⁻¹ * b₂ ∈ N := mkDiff hb₁ hb₂ hb_eq
    have hna : ⁅a₁⁻¹ * a₂, b₁⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hN_center ha_diff) b₁).symm
    have hnb : ⁅a₂, b₁⁻¹ * b₂⁆ = 1 :=
      commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp (hN_center hb_diff) a₂)
    calc ⁅a₁, b₁⁆ = ⁅a₁, b₁⁆ * ⁅a₁⁻¹ * a₂, b₁⁆ := by rw [hna, mul_one]
      _ = ⁅a₁ * (a₁⁻¹ * a₂), b₁⁆ :=
        (commutatorElement_mul_left_of_center (by rw [hna]; exact one_mem _)).symm
      _ = ⁅a₂, b₁⁆ := by rw [mul_inv_cancel_left]
      _ = ⁅a₂, b₁⁆ * ⁅a₂, b₁⁻¹ * b₂⁆ := by rw [hnb, mul_one]
      _ = ⁅a₂, b₁ * (b₁⁻¹ * b₂)⁆ :=
        (commutatorElement_mul_right_of_center (by rw [hnb]; exact one_mem _)).symm
      _ = ⁅a₂, b₂⁆ := by rw [mul_inv_cancel_left]
  let β : F → F → Additive N := fun x y ↦
    Additive.ofMul ⟨⁅lift x, lift y⁆, hcomm_mem (hlift_mem x) (hlift_mem y)⟩
  have hadd₁ : ∀ x y z, β (x + y) z = β x z + β y z := fun x y z ↦
    Additive.toMul.injective <| Subtype.ext <| by
      change ⁅lift (x + y), lift z⁆ = ⁅lift x, lift z⁆ * ⁅lift y, lift z⁆
      have hcz := hN_center (hcomm_mem (hlift_mem y) (hlift_mem z))
      rw [← commutatorElement_mul_left_of_center hcz]
      refine hcomm_eq (hlift_mem _) (P.mul_mem (hlift_mem x) (hlift_mem y))
        (hlift_mem z) (hlift_mem z) ?_ rfl
      simp [map_mul, (TauCeti.mem_affineTranslationSubgroup_iff _).mp (hlift_mem x), hlift_val]
  have hadd₂ : ∀ x y z, β x (y + z) = β x y + β x z := fun x y z ↦
    Additive.toMul.injective <| Subtype.ext <| by
      change ⁅lift x, lift (y + z)⁆ = ⁅lift x, lift y⁆ * ⁅lift x, lift z⁆
      have hcz := hN_center (hcomm_mem (hlift_mem x) (hlift_mem z))
      rw [← commutatorElement_mul_right_of_center hcz]
      refine hcomm_eq (hlift_mem x) (hlift_mem x)
        (hlift_mem _) (P.mul_mem (hlift_mem y) (hlift_mem z)) rfl ?_
      simp [map_mul, (TauCeti.mem_affineTranslationSubgroup_iff _).mp (hlift_mem y), hlift_val]
  have halt : ∀ x, β x x = 0 := fun x ↦
    Additive.toMul.injective <| Subtype.ext (commutatorElement_self (lift x))
  have hscale : ∀ (c : Fˣ) (x y : F), β (c * x) (c * y) = β x y := fun c x y ↦ by
    obtain ⟨g, hg⟩ := hπ_surj (SemidirectProduct.inr c)
    have hcm : ∀ w : F, g * lift w * g⁻¹ ∈ P := fun w ↦ by
      change π (g * lift w * g⁻¹) ∈ TauCeti.affineTranslationSubgroup F
      rw [TauCeti.mem_affineTranslationSubgroup_iff, map_mul, map_mul, map_inv,
        SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
        (TauCeti.mem_affineTranslationSubgroup_iff _).mp (hlift_mem w), mul_one, mul_inv_cancel]
    have hcv : ∀ w : F, (π (g * lift w * g⁻¹)).left.toAdd = (c : F) * w := fun w ↦ by
      simp [map_mul, map_inv, hg, (TauCeti.mem_affineTranslationSubgroup_iff _).mp (hlift_mem w),
        hlift_val]
    refine Additive.toMul.injective <| Subtype.ext ?_
    change ⁅lift ((c : F) * x), lift ((c : F) * y)⁆ = ⁅lift x, lift y⁆
    calc ⁅lift ((c : F) * x), lift ((c : F) * y)⁆
        = ⁅g * lift x * g⁻¹, g * lift y * g⁻¹⁆ :=
          hcomm_eq (hlift_mem _) (hcm x) (hlift_mem _) (hcm y)
            ((hlift_val _).trans (hcv x).symm) ((hlift_val _).trans (hcv y).symm)
      _ = ⁅lift x, lift y⁆ :=
          commutatorElement_conj_of_center (hN_center (hcomm_mem (hlift_mem x) (hlift_mem y)))
  constructor
  · intro hne4
    have hzero := alternating_scaleInvariant_eq_zero β hadd₁ hadd₂ halt hscale hne4
    rw [eq_bot_iff, Subgroup.commutator_le]
    intro a ha b hb
    rw [Subgroup.mem_bot]
    have h0 : ⁅lift (π a).left.toAdd, lift (π b).left.toAdd⁆ = 1 :=
      congrArg (fun z : Additive N ↦ ((Additive.toMul z : N) : G))
        (hzero (π a).left.toAdd (π b).left.toAdd)
    have hEq := hcomm_eq ha (hlift_mem _) hb (hlift_mem _) (hlift_val _).symm (hlift_val _).symm
    exact hEq.trans h0
  · intro h4
    obtain ⟨a, ha2, hβ⟩ := alternating_scaleInvariant_card_four β hadd₁ hadd₂ halt hscale h4
    let aG : G := ((Additive.toMul a : N) : G)
    have haG_sq : aG ^ 2 = 1 := by
      have h := congrArg (fun z : Additive N ↦ ((Additive.toMul z : N) : G)) ha2
      simpa [aG, pow_two] using h
    have hle_zpow : ⁅P, P⁆ ≤ Subgroup.zpowers aG := by
      rw [Subgroup.commutator_le]
      intro x hx y hy
      have hxy := hcomm_eq hx (hlift_mem _) hy (hlift_mem _) (hlift_val _).symm (hlift_val _).symm
      rcases hβ (π x).left.toAdd (π y).left.toAdd with h0 | ha_eq
      · have h1 : ⁅lift (π x).left.toAdd, lift (π y).left.toAdd⁆ = 1 :=
          congrArg (fun z : Additive N ↦ ((Additive.toMul z : N) : G)) h0
        rw [hxy, h1]; exact one_mem _
      · have h1 : ⁅lift (π x).left.toAdd, lift (π y).left.toAdd⁆ = aG :=
          congrArg (fun z : Additive N ↦ ((Additive.toMul z : N) : G)) ha_eq
        rw [hxy, h1]; exact Subgroup.mem_zpowers aG
    have _ : Finite (Subgroup.zpowers aG) :=
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by omega, haG_sq⟩).finite_zpowers
    have hcard_le : Nat.card ↥⁅P, P⁆ ≤ Nat.card (Subgroup.zpowers aG) :=
      Nat.card_mono (Set.toFinite _) hle_zpow
    exact hcard_le.trans <| by
      rw [Nat.card_zpowers]
      exact Nat.le_of_dvd (by omega) (orderOf_dvd_of_pow_eq_one haG_sq)

/-- Finiteness and cardinality formula for a central extension of $\mathrm{AGL}(1, q)$ by
$N = \langle y^{q-1} \rangle$ where $\mathrm{ord}(y) = (q - 1)s$ and $s \ge 1$. -/
theorem card_eq_of_centralExtAGL
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k)) :
    Finite G ∧ Nat.card G = p ^ k * (p ^ k - 1) * s := by
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two (p := p) hk
  have hfin_y : Finite (Subgroup.zpowers y) :=
    (orderOf_pos_iff.mp (by rw [hy]; exact Nat.mul_pos (by omega) hs)).finite_zpowers
  have hfin_N : Finite N := Finite.Set.subset (Subgroup.zpowers y : Set G) <|
    Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)
  have hfin_Q : Finite (G ⧸ N) := Finite.of_equiv _ e.symm.toEquiv
  have hfin_G : Finite G :=
    Finite.of_equiv ((G ⧸ N) × N) (Subgroup.groupEquivQuotientProdSubgroup (s := N)).symm
  have hcard_N : Nat.card N = s := by
    rw [Nat.card_zpowers, orderOf_pow' y (by omega : p ^ k - 1 ≠ 0), hy,
      Nat.gcd_eq_right (dvd_mul_right _ _), Nat.mul_div_cancel_left s (by omega)]
  have hcard_Q : Nat.card (G ⧸ N) = p ^ k * (p ^ k - 1) := by
    rw [Nat.card_congr e.toEquiv, TauCeti.card_affineGroup, GaloisField.card p k (by omega)]
  exact ⟨hfin_G, by rw [Subgroup.card_eq_card_quotient_mul_card_subgroup N, hcard_Q, hcard_N]⟩

private lemma orderOf_pi_y_right
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k)) :
    let π := e.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.zpowers (y ^ (p ^ k - 1))))
    orderOf (π y).right = p ^ k - 1 := by
  intro π
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two (p := p) hk
  have hord_qy : orderOf (QuotientGroup.mk' N y) = p ^ k - 1 := by
    rw [orderOf_eq_iff (by omega : 0 < p ^ k - 1)]
    refine ⟨by rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
               exact Subgroup.mem_zpowers _, fun m hmlt hmpos hpow ↦ ?_⟩
    rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hpow
    obtain ⟨t, ht⟩ := Subgroup.mem_zpowers_iff.mp hpow
    have hmod := zpow_eq_zpow_iff_modEq.mp
      (by simpa [zpow_mul, zpow_natCast] using ht : y ^ ((p ^ k - 1 : ℕ) * t : ℤ) = y ^ (m : ℤ))
    have hdvd_ord : ((p ^ k - 1 : ℕ) : ℤ) ∣ (orderOf y : ℤ) := by
      rw [hy]; exact_mod_cast dvd_mul_right (p ^ k - 1) s
    have hdvd_diff := hdvd_ord.trans (Int.modEq_iff_dvd.mp hmod.symm)
    have hdvd_m : ((p ^ k - 1 : ℕ) : ℤ) ∣ (m : ℤ) := by
      simpa using dvd_sub (dvd_mul_right ((p ^ k - 1 : ℕ) : ℤ) t) hdvd_diff
    exact absurd (Nat.le_of_dvd hmpos (Int.ofNat_dvd.mp hdvd_m)) (not_le.mpr hmlt)
  have hord_piy : orderOf (π y) = p ^ k - 1 := by
    change orderOf (e (QuotientGroup.mk' N y)) = p ^ k - 1
    rw [MulEquiv.orderOf_eq, hord_qy]
  set u := (π y).right
  have hd_dvd_q1 : orderOf u ∣ p ^ k - 1 := by
    have hcard : Nat.card (GaloisField p k)ˣ = p ^ k - 1 := by
      rw [Nat.card_units, GaloisField.card p k (by omega)]
    exact hcard ▸ orderOf_dvd_natCard u
  have htr : ((π y) ^ orderOf u).right = 1 := by
    change SemidirectProduct.rightHom ((π y) ^ orderOf u) = 1
    rw [map_pow]; exact pow_orderOf_eq_one u
  have hpow_p : ((π y) ^ orderOf u) ^ p = 1 := by
    have h1 : (π y) ^ orderOf u = SemidirectProduct.inl ((π y) ^ orderOf u).left :=
      SemidirectProduct.ext rfl htr
    rw [h1, ← map_pow]
    have hx_p : (((π y) ^ orderOf u).left) ^ p = 1 :=
      Multiplicative.toAdd.injective (by simp [toAdd_pow, CharP.cast_eq_zero])
    rw [hx_p, map_one]
  have hq1_dvd_d : p ^ k - 1 ∣ orderOf u :=
    (coprime_prime_pow_sub_one (p := p) hk).dvd_of_dvd_mul_right
      (hord_piy ▸ orderOf_dvd_of_pow_eq_one (by rwa [pow_mul]))
  exact Nat.dvd_antisymm hd_dvd_q1 hq1_dvd_d

private lemma commutator_eq_conj_range_of_abelian_normal
    {H : Type*} [Group H] (A : Subgroup H) [hA : A.Normal] (y : H)
    (hA_comm : ∀ a b : A, a * b = b * a)
    (hH_gen : ∀ h : H, ∃ a ∈ A, ∃ m : ℤ, h = a * y ^ m) :
    let φ : A →* A :=
      { toFun := fun a ↦ ⟨⁅y, (a : H)⁆, A.mul_mem (hA.conj_mem _ a.2 y) (A.inv_mem a.2)⟩
        map_one' := Subtype.ext (commutatorElement_one_right y)
        map_mul' := fun a b ↦ Subtype.ext <| by
          have hcb : (y * (b : H) * y⁻¹) * (b : H)⁻¹ ∈ A :=
            A.mul_mem (hA.conj_mem _ b.2 y) (A.inv_mem b.2)
          have hcomm : ((y * (b : H) * y⁻¹) * (b : H)⁻¹) * (a : H)⁻¹ =
              (a : H)⁻¹ * ((y * (b : H) * y⁻¹) * (b : H)⁻¹) :=
            congrArg Subtype.val (hA_comm ⟨_, hcb⟩ ⟨_, A.inv_mem a.2⟩)
          change ⁅y, (a : H) * (b : H)⁆ = ⁅y, (a : H)⁆ * ⁅y, (b : H)⁆
          calc y * ((a : H) * (b : H)) * y⁻¹ * ((a : H) * (b : H))⁻¹
              = (y * (a : H) * y⁻¹) * (((y * (b : H) * y⁻¹) * (b : H)⁻¹) * (a : H)⁻¹) := by group
            _ = (y * (a : H) * y⁻¹) * ((a : H)⁻¹ * ((y * (b : H) * y⁻¹) * (b : H)⁻¹)) := by
                rw [hcomm]
            _ = ⁅y, (a : H)⁆ * ⁅y, (b : H)⁆ := by simp only [commutatorElement_def]; group }
    φ.range.map A.subtype = commutator H := by
  intro φ
  set R : Subgroup H := φ.range.map A.subtype
  have hR_norm : R.Normal := ⟨fun r hr x ↦ by
    obtain ⟨a, ha, m, rfl⟩ := hH_gen x
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hr
    let c : A := ⟨y ^ m * (b : H) * (y ^ m)⁻¹, hA.conj_mem _ b.2 (y ^ m)⟩
    have hc : y ^ m * (φ b : H) * (y ^ m)⁻¹ = (φ c : H) := by
      change y ^ m * ⁅y, (b : H)⁆ * (y ^ m)⁻¹ = ⁅y, y ^ m * (b : H) * (y ^ m)⁻¹⁆
      simp only [commutatorElement_def]; group
    have hcomm : a * (φ c : H) = (φ c : H) * a := congrArg Subtype.val (hA_comm ⟨a, ha⟩ (φ c))
    have htot : a * y ^ m * (φ b : H) * (a * y ^ m)⁻¹ = (φ c : H) := by
      calc a * y ^ m * (φ b : H) * (a * y ^ m)⁻¹
          = a * (y ^ m * (φ b : H) * (y ^ m)⁻¹) * a⁻¹ := by group
        _ = (φ c : H) * a * a⁻¹ := by rw [hc, hcomm]
        _ = (φ c : H) := mul_inv_cancel_right _ _
    change a * y ^ m * (φ b : H) * (a * y ^ m)⁻¹ ∈ R
    rw [htot]; exact ⟨φ c, ⟨c, rfl⟩, rfl⟩⟩
  refine le_antisymm (by rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
                         exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _)
                           (Subgroup.mem_top _)) ?_
  rw [commutator_eq_closure, Subgroup.closure_le]
  rintro _ ⟨x₁, x₂, rfl⟩
  rw [SetLike.mem_coe, ← QuotientGroup.eq_one_iff]
  change QuotientGroup.mk' R ⁅x₁, x₂⁆ = 1
  rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
  obtain ⟨a₁, ha₁, m₁, rfl⟩ := hH_gen x₁
  obtain ⟨a₂, ha₂, m₂, rfl⟩ := hH_gen x₂
  have hAA : QuotientGroup.mk' R a₁ * QuotientGroup.mk' R a₂ =
      QuotientGroup.mk' R a₂ * QuotientGroup.mk' R a₁ := by
    rw [← map_mul, ← map_mul]
    have h := congrArg Subtype.val (hA_comm ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩)
    exact congrArg (QuotientGroup.mk' R) h
  have hyA : ∀ (u : H) (n : ℤ), u ∈ A →
      QuotientGroup.mk' R y ^ n * QuotientGroup.mk' R u =
        QuotientGroup.mk' R u * QuotientGroup.mk' R y ^ n := fun u n hu ↦ by
    refine Commute.zpow_left ?_ n
    rw [Commute, SemiconjBy, ← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨φ ⟨u, hu⟩, ⟨_, rfl⟩, rfl⟩
  have hYY : QuotientGroup.mk' R y ^ m₁ * QuotientGroup.mk' R y ^ m₂ =
      QuotientGroup.mk' R y ^ m₂ * QuotientGroup.mk' R y ^ m₁ := Commute.zpow_zpow_self _ m₁ m₂
  simp only [map_mul, map_zpow]
  calc QuotientGroup.mk' R a₁ * QuotientGroup.mk' R y ^ m₁ *
        (QuotientGroup.mk' R a₂ * QuotientGroup.mk' R y ^ m₂)
      = QuotientGroup.mk' R a₁ * (QuotientGroup.mk' R y ^ m₁ * QuotientGroup.mk' R a₂) *
          QuotientGroup.mk' R y ^ m₂ := by group
    _ = (QuotientGroup.mk' R a₁ * QuotientGroup.mk' R a₂) *
          (QuotientGroup.mk' R y ^ m₁ * QuotientGroup.mk' R y ^ m₂) := by
        rw [hyA a₂ m₁ ha₂]; group
    _ = (QuotientGroup.mk' R a₂ * QuotientGroup.mk' R a₁) *
          (QuotientGroup.mk' R y ^ m₂ * QuotientGroup.mk' R y ^ m₁) := by rw [hAA, hYY]
    _ = QuotientGroup.mk' R a₂ * (QuotientGroup.mk' R a₁ * QuotientGroup.mk' R y ^ m₂) *
          QuotientGroup.mk' R y ^ m₁ := by group
    _ = QuotientGroup.mk' R a₂ * QuotientGroup.mk' R y ^ m₂ *
          (QuotientGroup.mk' R a₁ * QuotientGroup.mk' R y ^ m₁) := by
        rw [← hyA a₁ m₂ ha₁]; group

private lemma commutator_inf_N_eq_commutator_preimage
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq2 : p ^ k ≠ 2) :
    let N := Subgroup.zpowers (y ^ (p ^ k - 1))
    let π := e.toMonoidHom.comp (QuotientGroup.mk' N)
    let P := (TauCeti.affineTranslationSubgroup (GaloisField p k)).comap π
    commutator G ⊓ N = ⁅P, P⁆ := by
  intro N π P
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two (p := p) hk
  have hge3 : 3 ≤ p ^ k := by omega
  have hfin_G : Finite G := (card_eq_of_centralExtAGL hk hs y hy e).1
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hπ_ker : π.ker = N := by ext g; simp [π]
  have hPP_le_N : ⁅P, P⁆ ≤ N := central_commutator_preimage_le_ker e
  have hord_u : orderOf (π y).right = p ^ k - 1 := orderOf_pi_y_right hk y hy e
  have hG_eq_Py : ∀ g : G, ∃ a ∈ P, ∃ m : ℤ, g = a * y ^ m := fun g ↦ by
    have htop : Subgroup.zpowers (π y).right = ⊤ := Subgroup.eq_top_of_card_eq _ <| by
      rw [Nat.card_zpowers, hord_u, Nat.card_units, GaloisField.card p k (by omega)]
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ Subgroup.mem_top (π g).right)
    refine ⟨g * (y ^ m)⁻¹, ?_, m, by group⟩
    change π (g * (y ^ m)⁻¹) ∈ TauCeti.affineTranslationSubgroup (GaloisField p k)
    rw [TauCeti.mem_affineTranslationSubgroup_iff]
    change SemidirectProduct.rightHom (π (g * (y ^ m)⁻¹)) = 1
    rw [map_mul, map_inv, map_zpow, map_mul, map_inv, map_zpow]
    exact mul_inv_eq_one.mpr hm.symm
  set K := ⁅P, P⁆
  have hK_norm : K.Normal := Subgroup.normal_of_le_center (hPP_le_N.trans hN_center)
  let qK : G →* G ⧸ K := QuotientGroup.mk' K
  have hqK_surj : Function.Surjective qK := QuotientGroup.mk'_surjective K
  set Pbar : Subgroup (G ⧸ K) := P.map qK
  set Nbar : Subgroup (G ⧸ K) := N.map qK
  set ybar : G ⧸ K := qK y
  have hP_norm : P.Normal := inferInstance
  have hPbar_norm : Pbar.Normal := Subgroup.Normal.map hP_norm qK hqK_surj
  have hPbar_comm : ∀ a b : Pbar, a * b = b * a := by
    rintro ⟨_, a, ha, rfl⟩ ⟨_, b, hb, rfl⟩
    apply Subtype.ext
    change qK a * qK b = qK b * qK a
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)
  have hNbar_center : Nbar ≤ Subgroup.center (G ⧸ K) := by
    rintro _ ⟨n, hn, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro x; obtain ⟨g, rfl⟩ := hqK_surj x
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp (hN_center hn) g]
  have hQ_gen : ∀ x : G ⧸ K, ∃ a ∈ Pbar, ∃ m : ℤ, x = a * ybar ^ m := fun x ↦ by
    obtain ⟨g, rfl⟩ := hqK_surj x
    obtain ⟨a, ha, m, rfl⟩ := hG_eq_Py g
    exact ⟨qK a, ⟨a, ha, rfl⟩, m, by simp [ybar, map_mul, map_zpow]⟩
  have hR_eq_comm := commutator_eq_conj_range_of_abelian_normal Pbar ybar hPbar_comm hQ_gen
  dsimp only at hR_eq_comm
  set φ : Pbar →* Pbar :=
    { toFun := fun a ↦ ⟨⁅ybar, (a : G ⧸ K)⁆,
        Pbar.mul_mem (hPbar_norm.conj_mem _ a.2 ybar) (Pbar.inv_mem a.2)⟩
      map_one' := Subtype.ext (commutatorElement_one_right ybar)
      map_mul' := fun a b ↦ Subtype.ext <| by
        have hcb : (ybar * (b : G ⧸ K) * ybar⁻¹) * (b : G ⧸ K)⁻¹ ∈ Pbar :=
          Pbar.mul_mem (hPbar_norm.conj_mem _ b.2 ybar) (Pbar.inv_mem b.2)
        have hcomm : ((ybar * (b : G ⧸ K) * ybar⁻¹) * (b : G ⧸ K)⁻¹) * (a : G ⧸ K)⁻¹ =
            (a : G ⧸ K)⁻¹ * ((ybar * (b : G ⧸ K) * ybar⁻¹) * (b : G ⧸ K)⁻¹) :=
          congrArg Subtype.val (hPbar_comm ⟨_, hcb⟩ ⟨_, Pbar.inv_mem a.2⟩)
        change ⁅ybar, (a : G ⧸ K) * (b : G ⧸ K)⁆ = ⁅ybar, (a : G ⧸ K)⁆ * ⁅ybar, (b : G ⧸ K)⁆
        calc ybar * ((a : G ⧸ K) * (b : G ⧸ K)) * ybar⁻¹ * ((a : G ⧸ K) * (b : G ⧸ K))⁻¹
            = (ybar * (a : G ⧸ K) * ybar⁻¹) *
                (((ybar * (b : G ⧸ K) * ybar⁻¹) * (b : G ⧸ K)⁻¹) * (a : G ⧸ K)⁻¹) := by group
          _ = (ybar * (a : G ⧸ K) * ybar⁻¹) *
                ((a : G ⧸ K)⁻¹ * ((ybar * (b : G ⧸ K) * ybar⁻¹) * (b : G ⧸ K)⁻¹)) := by rw [hcomm]
          _ = ⁅ybar, (a : G ⧸ K)⁆ * ⁅ybar, (b : G ⧸ K)⁆ := by
              simp only [commutatorElement_def]; group }
  set R : Subgroup (G ⧸ K) := φ.range.map Pbar.subtype
  have hφ_ker : φ.ker = Nbar.subgroupOf Pbar := by
    ext ⟨x, hx⟩
    simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, Subgroup.coe_one]
    constructor
    · intro h1
      obtain ⟨g, hgP, rfl⟩ := hx
      have hbar : qK ⁅y, g⁆ = 1 := by rw [map_commutatorElement]; exact h1
      have hcomm_N : ⁅y, g⁆ ∈ N := hPP_le_N ((QuotientGroup.eq_one_iff _).mp hbar)
      have hpi_comm : ⁅π y, π g⁆ = 1 := by
        rw [← map_commutatorElement, ← MonoidHom.mem_ker, hπ_ker]; exact hcomm_N
      have hleft : (((π y).right : GaloisField p k) - 1) * (π g).left.toAdd = 0 := by
        have h := congrArg (fun z : TauCeti.AffineGroup (GaloisField p k) ↦ z.left.toAdd) hpi_comm
        rw [TauCeti.AffineGroup.commutatorElement_left_toAdd_of_commRing,
          (TauCeti.mem_affineTranslationSubgroup_iff _).mp hgP] at h
        simpa using h
      have hu_ne1 : ((π y).right : GaloisField p k) - 1 ≠ 0 := fun h0 ↦ by
        have hu1 : (π y).right = 1 := Units.ext (sub_eq_zero.mp h0)
        rw [hu1, orderOf_one] at hord_u; omega
      refine ⟨g, ?_, rfl⟩
      rw [← hπ_ker]
      exact MonoidHom.mem_ker.mpr <| SemidirectProduct.ext (Multiplicative.toAdd.injective
        ((mul_eq_zero.mp hleft).resolve_left hu_ne1))
        ((TauCeti.mem_affineTranslationSubgroup_iff _).mp hgP)
    · intro hxN
      exact commutatorElement_eq_one_iff_mul_comm.mpr
        (Subgroup.mem_center_iff.mp (hNbar_center hxN) ybar)
  have hcard_R : Nat.card R = p ^ k := by
    have h1 : Nat.card R = Nat.card (Pbar ⧸ Nbar.subgroupOf Pbar) := by
      rw [← hφ_ker]
      let eR : φ.range ≃ R := Equiv.ofBijective
        (fun x : φ.range ↦ (⟨x.1.1, x.1, x.2, rfl⟩ : R))
        ⟨fun a b h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : R ↦ z.1) h)),
          fun ⟨_, a, ha, rfl⟩ ↦ ⟨⟨a, ha⟩, rfl⟩⟩
      exact (Nat.card_congr eR.symm).trans
        (Nat.card_congr (QuotientGroup.quotientKerEquivRange φ).symm.toEquiv)
    let ψ : G ⧸ K →* TauCeti.AffineGroup (GaloisField p k) :=
      QuotientGroup.lift K π (fun _ hx ↦ hπ_ker.symm ▸ hPP_le_N hx)
    let ψP : Pbar →* TauCeti.affineTranslationSubgroup (GaloisField p k) :=
      { toFun := fun a ↦ ⟨ψ a.1, by obtain ⟨g, hg, hga⟩ := a.2; rw [← hga]; exact hg⟩
        map_one' := Subtype.ext (map_one ψ)
        map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _) }
    have hψP_surj : Function.Surjective ψP := fun ⟨t, ht⟩ ↦ by
      obtain ⟨g, hg⟩ := hπ_surj t
      refine ⟨⟨qK g, g, by change π g ∈ TauCeti.affineTranslationSubgroup _; rwa [hg], rfl⟩,
        Subtype.ext (by simpa [ψP, ψ, qK] using hg)⟩
    have hψP_ker : ψP.ker = Nbar.subgroupOf Pbar := by
      ext ⟨x, hx⟩
      obtain ⟨g, hgP, rfl⟩ := hx
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, Subtype.ext_iff, Subgroup.coe_one]
      change π g = 1 ↔ qK g ∈ Nbar
      rw [← MonoidHom.mem_ker, hπ_ker]
      exact ⟨fun hgN ↦ ⟨g, hgN, rfl⟩, fun ⟨n, hnN, hng⟩ ↦ by
        simpa using N.mul_mem hnN (hPP_le_N (QuotientGroup.eq.mp hng))⟩
    rw [h1, Nat.card_congr ((QuotientGroup.quotientMulEquivOfEq hψP_ker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective ψP hψP_surj)).toEquiv,
      TauCeti.card_affineTranslationSubgroup, GaloisField.card p k (by omega)]
  have hbar_inf : commutator (G ⧸ K) ⊓ Nbar = ⊥ := by
    rw [eq_bot_iff]
    intro z ⟨hz_comm, hz_Nbar⟩
    rw [Subgroup.mem_bot]
    have hz_R : z ∈ R := hR_eq_comm.symm ▸ hz_comm
    have ⟨_, ⟨a, rfl⟩, hza⟩ := hz_R
    have hstep : ybar * (a : G ⧸ K) * ybar⁻¹ = z * (a : G ⧸ K) := by rw [← hza]; simp [φ]; group
    have hpow : ∀ n : ℕ, ybar ^ n * (a : G ⧸ K) * (ybar ^ n)⁻¹ = z ^ n * (a : G ⧸ K) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hzc := Subgroup.mem_center_iff.mp (hNbar_center (Nbar.pow_mem hz_Nbar n)) ybar
        calc ybar ^ (n + 1) * (a : G ⧸ K) * (ybar ^ (n + 1))⁻¹
            = ybar * (ybar ^ n * (a : G ⧸ K) * (ybar ^ n)⁻¹) * ybar⁻¹ := by
              rw [pow_succ', mul_inv_rev]; group
          _ = (ybar * z ^ n) * ((a : G ⧸ K) * ybar⁻¹) := by rw [ih]; group
          _ = z ^ n * (ybar * (a : G ⧸ K) * ybar⁻¹) := by rw [hzc]; group
          _ = z ^ (n + 1) * (a : G ⧸ K) := by rw [hstep, pow_succ]; group
    have hyq1_c : ybar ^ (p ^ k - 1) ∈ Subgroup.center (G ⧸ K) :=
      hNbar_center ⟨y ^ (p ^ k - 1), Subgroup.mem_zpowers _, by simp [ybar, map_pow]⟩
    have hzq1 : z ^ (p ^ k - 1) = 1 := by
      have h1 : ybar ^ (p ^ k - 1) * (a : G ⧸ K) * (ybar ^ (p ^ k - 1))⁻¹ = (a : G ⧸ K) := by
        rw [(Subgroup.mem_center_iff.mp hyq1_c (a : G ⧸ K)).symm, mul_inv_cancel_right]
      exact mul_right_cancel ((h1 ▸ hpow (p ^ k - 1)).symm.trans (one_mul _).symm)
    have hpowR : (⟨z, hz_R⟩ : R) ^ (p ^ k) = 1 :=
      orderOf_dvd_iff_pow_eq_one.mp (hcard_R ▸ orderOf_dvd_natCard (⟨z, hz_R⟩ : R))
    have hzq : z ^ (p ^ k) = 1 := congrArg Subtype.val hpowR
    rw [show p ^ k = (p ^ k - 1) + 1 by omega, pow_succ, hzq1, one_mul] at hzq
    exact hzq
  refine le_antisymm (fun g ⟨hg_c, hg_N⟩ ↦ (QuotientGroup.eq_one_iff g).mp <| by
    have h1 : qK g ∈ commutator (G ⧸ K) ⊓ Nbar :=
      ⟨(map_commutator_of_surjective hqK_surj) ▸ ⟨g, hg_c, rfl⟩, g, hg_N, rfl⟩
    rwa [hbar_inf, Subgroup.mem_bot] at h1)
    (le_inf (Subgroup.commutator_mono le_top le_top) hPP_le_N)

/-- **Proposition 1 (`prop:Schur`), exceptional case $q = 4$**: if $G$ is a central extension of
$\mathrm{AGL}(1, 4)$ by $N = \langle y^3 \rangle$ with $\mathrm{ord}(y) = 3s$ ($s \ge 1$), then
$|G' \cap N| \le 2$. -/
theorem prop_Schur_q_eq_four
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq : p ^ k = 4) :
    Nat.card ↥(commutator G ⊓ Subgroup.zpowers (y ^ (p ^ k - 1))) ≤ 2 := by
  rw [commutator_inf_N_eq_commutator_preimage hk hs y hy hN_center e (by omega)]
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  exact (central_commutator_preimage_dichotomy hN_center e).2
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hq])

/-- **Proposition 1 (`prop:Schur`), repaired for $q \notin \{2, 4\}$**: if $G$ is a central
extension of $\mathrm{AGL}(1, q)$ ($q = p^k \notin \{2, 4\}$) by $N = \langle y^{q-1} \rangle$ with
$\mathrm{ord}(y) = (q - 1)s$ ($s \ge 1$), then $G' \cap N = 1$, $G' \cap \langle y \rangle = 1$,
$G' \cong (\mathbb{F}_q, +) \cong C_p^k$, $|G'| = q$, and $G'$ and $\langle y \rangle$ are
complementary subgroups of $G$. -/
theorem prop_Schur_ne_two_four
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4) :
    commutator G ⊓ Subgroup.zpowers (y ^ (p ^ k - 1)) = ⊥ ∧
    commutator G ⊓ Subgroup.zpowers y = ⊥ ∧
    Nonempty (commutator G ≃* Multiplicative (GaloisField p k)) ∧
    Nonempty (commutator G ≃* Multiplicative (Fin k → ZMod p)) ∧
    Nat.card (commutator G) = p ^ k ∧
    (commutator G).IsComplement' (Subgroup.zpowers y) := by
  set N := Subgroup.zpowers (y ^ (p ^ k - 1))
  set π := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hge2 : 2 ≤ p ^ k := prime_pow_ge_two (p := p) hk
  have ⟨hfin_G, hcard_G⟩ := card_eq_of_centralExtAGL hk hs y hy e
  have hπ_surj : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  have hπ_ker : π.ker = N := by ext g; simp [π]
  have hinf_N : commutator G ⊓ N = ⊥ := by
    rw [commutator_inf_N_eq_commutator_preimage hk hs y hy hN_center e hq2]
    let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
    exact (central_commutator_preimage_dichotomy hN_center e).1
      (by rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega)]; exact hq4)
  have hord_u : orderOf (π y).right = p ^ k - 1 := orderOf_pi_y_right hk y hy e
  have hinf_y : commutator G ⊓ Subgroup.zpowers y = ⊥ := by
    rw [eq_bot_iff]
    intro g ⟨hg_comm, hg_y⟩
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg_y
    have hpi_tr : π (y ^ m) ∈ TauCeti.affineTranslationSubgroup (GaloisField p k) :=
      TauCeti.AffineGroup.commutator_le_translation _ <|
        (map_commutator_of_surjective hπ_surj) ▸ ⟨y ^ m, hg_comm, rfl⟩
    have hu_pow : (π y).right ^ m = 1 := by
      have hr : SemidirectProduct.rightHom (π (y ^ m)) = 1 :=
        (TauCeti.mem_affineTranslationSubgroup_iff _).mp hpi_tr
      simpa [map_zpow] using hr
    have hdvd : ((p ^ k - 1 : ℕ) : ℤ) ∣ m := hord_u ▸ orderOf_dvd_iff_zpow_eq_one.mpr hu_pow
    obtain ⟨r, rfl⟩ := hdvd
    have hmem_N : y ^ (((p ^ k - 1 : ℕ) : ℤ) * r) ∈ N := by
      rw [zpow_mul, zpow_natCast]; exact Subgroup.zpow_mem N (Subgroup.mem_zpowers _) r
    exact Subgroup.mem_bot.mp (hinf_N ▸ (⟨hg_comm, hmem_N⟩ : _ ∈ commutator G ⊓ N))
  have _ : Nontrivial (GaloisField p k)ˣ := Finite.one_lt_card_iff_nontrivial.mp <| by
    rw [Nat.card_units, GaloisField.card p k (by omega)]; omega
  have hcomm_map : (commutator G).map π = TauCeti.affineTranslationSubgroup (GaloisField p k) := by
    rw [map_commutator_of_surjective hπ_surj,
      TauCeti.AffineGroup.commutator_eq_translation (GaloisField p k)]
  let f_tr : commutator G →* TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    { toFun := fun g ↦ ⟨π g.1, hcomm_map ▸ ⟨g.1, g.2, rfl⟩⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul π _ _) }
  let e_tr : commutator G ≃* TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    MulEquiv.ofBijective f_tr ⟨fun a b hab ↦ Subtype.ext <| inv_mul_eq_one.mp <|
      Subgroup.mem_bot.mp <| hinf_N ▸ (⟨(commutator G).mul_mem ((commutator G).inv_mem a.2) b.2,
        hπ_ker ▸ (MonoidHom.mem_ker.mpr <| by
          rw [map_mul, map_inv, inv_mul_eq_one]; exact congrArg Subtype.val hab)⟩ :
        a.1⁻¹ * b.1 ∈ commutator G ⊓ N),
      fun ⟨t, ht⟩ ↦ by obtain ⟨g, hg, rfl⟩ := hcomm_map ▸ ht; exact ⟨⟨g, hg⟩, rfl⟩⟩
  let e_inl : Multiplicative (GaloisField p k) ≃*
      TauCeti.affineTranslationSubgroup (GaloisField p k) :=
    { toFun := fun x ↦ ⟨SemidirectProduct.inl x, by simp⟩
      invFun := fun t ↦ t.1.left
      left_inv := fun _ ↦ rfl
      right_inv := fun t ↦ Subtype.ext (SemidirectProduct.ext rfl
        ((TauCeti.mem_affineTranslationSubgroup_iff t.1).mp t.2).symm)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _) }
  let e_field : commutator G ≃* Multiplicative (GaloisField p k) := e_tr.trans e_inl.symm
  let b := Module.finBasisOfFinrankEq (ZMod p) (GaloisField p k) (GaloisField.finrank p (by omega))
  let e_vec : commutator G ≃* Multiplicative (Fin k → ZMod p) :=
    e_field.trans b.equivFun.toAddEquiv.toMultiplicative
  have hcard_comm : Nat.card (commutator G) = p ^ k := by
    rw [Nat.card_congr e_field.toEquiv, Nat.card_congr Multiplicative.toAdd,
      GaloisField.card p k (by omega)]
  have hcomp : (commutator G).IsComplement' (Subgroup.zpowers y) := by
    rw [Subgroup.isComplement'_def, Subgroup.isComplement_iff_bijective]
    have hinj : Function.Injective
        (fun x : (commutator G) × (Subgroup.zpowers y) ↦ (x.1 : G) * (x.2 : G)) := by
      rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩ heq
      dsimp only at heq
      have hmem : a₂⁻¹ * a₁ ∈ commutator G ⊓ Subgroup.zpowers y :=
        ⟨(commutator G).mul_mem ((commutator G).inv_mem ha₂) ha₁,
          by have h : a₂⁻¹ * a₁ = b₂ * b₁⁻¹ := by
               calc a₂⁻¹ * a₁ = a₂⁻¹ * (a₁ * b₁) * b₁⁻¹ := by group
                 _ = b₂ * b₁⁻¹ := by rw [heq]; group
             rw [h]; exact (Subgroup.zpowers y).mul_mem hb₂ ((Subgroup.zpowers y).inv_mem hb₁)⟩
      have ha : a₁ = a₂ := (inv_mul_eq_one.mp (Subgroup.mem_bot.mp (hinf_y ▸ hmem))).symm
      subst ha
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
    have hcard_prod : Nat.card ((commutator G) × (Subgroup.zpowers y)) = Nat.card G := by
      rw [Nat.card_prod, hcard_comm, Nat.card_zpowers, hy, hcard_G, mul_assoc]
    exact hinj.bijective_of_nat_card_le (le_of_eq hcard_prod.symm)
  exact ⟨hinf_N, hinf_y, ⟨e_field⟩, ⟨e_vec⟩, hcard_comm, hcomp⟩

/-- For $q = p^k \notin \{2, 4\}$, the abelianization of $G$ is explicitly isomorphic to
$\langle y \rangle$, mapping `Group.Abelianization.of y` to `y`. -/
noncomputable def abelianizationMulEquivZPowers
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4) :
    Group.Abelianization G ≃* Subgroup.zpowers y := by
  have hP := prop_Schur_ne_two_four hk hs y hy hN_center e hq2 hq4
  let f : Subgroup.zpowers y →* Group.Abelianization G :=
    Group.Abelianization.of.comp (Subgroup.zpowers y).subtype
  have hinj : Function.Injective f := (injective_iff_map_eq_one f).mpr fun ⟨g, hg⟩ h1 ↦
    Subtype.ext <| Subgroup.mem_bot.mp <| hP.2.1 ▸
      (⟨by simpa [f, ← Group.Abelianization.ker_of] using h1, hg⟩ : g ∈ commutator G ⊓
        Subgroup.zpowers y)
  have hsurj : Function.Surjective f := fun x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨⟨⟨c, hc⟩, ⟨z, hz⟩⟩, hcz⟩ := hP.2.2.2.2.2.2 g
    dsimp only at hcz
    have hc1 : Group.Abelianization.of c = 1 := MonoidHom.mem_ker.mp (Group.Abelianization.ker_of G
      ▸ hc)
    refine ⟨⟨z, hz⟩, ?_⟩
    change Group.Abelianization.of z = Group.Abelianization.of g
    rw [← hcz, map_mul, hc1, one_mul]
  exact (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm

/-- `abelianizationMulEquivZPowers` sends `Group.Abelianization.of y` to
`⟨y, Subgroup.mem_zpowers y⟩`. -/
@[simp]
theorem abelianizationMulEquivZPowers_of_y
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4) :
    abelianizationMulEquivZPowers hk hs y hy hN_center e hq2 hq4 (Group.Abelianization.of y) =
      ⟨y, Subgroup.mem_zpowers y⟩ :=
  (abelianizationMulEquivZPowers hk hs y hy hN_center e hq2 hq4).symm.injective <| by
    rw [MulEquiv.symm_apply_apply]; rfl

/-- For $q = p^k \notin \{2, 4\}$, the image `Group.Abelianization.of y` has order
`(p ^ k - 1) * s`. -/
theorem orderOf_abelianization_of_y
    {G : Type*} [Group G]
    {p k s : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (hs : 1 ≤ s)
    (y : G) (hy : orderOf y = (p ^ k - 1) * s)
    (hN_center : Subgroup.zpowers (y ^ (p ^ k - 1)) ≤ Subgroup.center G)
    [(Subgroup.zpowers (y ^ (p ^ k - 1))).Normal]
    (e : (G ⧸ Subgroup.zpowers (y ^ (p ^ k - 1))) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq2 : p ^ k ≠ 2) (hq4 : p ^ k ≠ 4) :
    orderOf (Group.Abelianization.of y) = (p ^ k - 1) * s := by
  let φ := abelianizationMulEquivZPowers hk hs y hy hN_center e hq2 hq4
  rw [← φ.orderOf_eq, abelianizationMulEquivZPowers_of_y, Subgroup.orderOf_mk, hy]

/-- When $q = p^k = 2$, any central extension $G$ of $\mathrm{AGL}(1, 2)$ is abelian, so its
commutator subgroup is trivial (`commutator G = ⊥`). -/
theorem commutator_eq_bot_of_q_eq_two
    {G : Type*} [Group G]
    {p k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {N : Subgroup G} [N.Normal] (hN_center : N ≤ Subgroup.center G)
    (e : (G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField p k))
    (hq : p ^ k = 2) :
    commutator G = ⊥ := by
  let _ : Fintype (GaloisField p k) := Fintype.ofFinite (GaloisField p k)
  have hsub_u : Subsingleton (GaloisField p k)ˣ := Finite.card_le_one_iff_subsingleton.mp <| by
    rw [Nat.card_units, GaloisField.card p k (by omega), hq]
  set π := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have hP_top : (TauCeti.affineTranslationSubgroup (GaloisField p k)).comap π = ⊤ := by
    ext g; simp [TauCeti.mem_affineTranslationSubgroup_iff, Subsingleton.elim (π g).right 1]
  rw [commutator_def, ← hP_top]
  exact (central_commutator_preimage_dichotomy hN_center e).1
    (by rw [← Nat.card_eq_fintype_card, GaloisField.card p k (by omega), hq]; decide)

/-- **Erratum 1 counterexample (`prop:Schur` at $q = 2$)**: taking $p = 2$, $k = 1$, $s = 1$,
$G = \mathrm{AGL}(1, \mathbb{F}_2)$, $y = 1$, and $N = \langle y^1 \rangle = 1$ satisfies every
hypothesis of Proposition 1 with $q = 2 \ne 4$, yet $G' = 1$ has order $1$ and is not isomorphic
to $C_2$. -/
theorem erratum_prop_Schur_q_eq_two :
    let G := TauCeti.AffineGroup (ZMod 2)
    let y : G := 1
    let N := Subgroup.zpowers (y ^ (2 ^ 1 - 1))
    orderOf y = (2 ^ 1 - 1) * 1 ∧
    N ≤ Subgroup.center G ∧
    Nonempty ((G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField 2 1)) ∧
    2 ^ 1 ≠ 4 ∧
    commutator G = ⊥ ∧
    Nat.card (commutator G) = 1 ∧
    IsEmpty (commutator G ≃* Multiplicative (Fin 1 → ZMod 2)) := by
  let G := TauCeti.AffineGroup (ZMod 2)
  let y : G := 1
  let N := Subgroup.zpowers (y ^ (2 ^ 1 - 1))
  have hN_bot : N = ⊥ := by simp [N, y]
  have hcenter : N ≤ Subgroup.center G := hN_bot ▸ bot_le
  have he : Nonempty ((G ⧸ N) ≃* TauCeti.AffineGroup (GaloisField 2 1)) :=
    ⟨((QuotientGroup.quotientMulEquivOfEq hN_bot).trans QuotientGroup.quotientBot).trans
      (TauCeti.AffineGroup.congr (GaloisField.equivZmodP 2).symm.toRingEquiv)⟩
  have hcomm : commutator G = ⊥ := by
    obtain ⟨e⟩ := he
    exact commutator_eq_bot_of_q_eq_two (p := 2) (k := 1) le_rfl hcenter e rfl
  have hcard : Nat.card (commutator G) = 1 := hcomm ▸ Nat.card_unique
  have hempty : IsEmpty (commutator G ≃* Multiplicative (Fin 1 → ZMod 2)) := ⟨fun φ ↦ by
    have hc := Nat.card_congr φ.toEquiv
    rw [hcard, Nat.card_congr Multiplicative.toAdd, Nat.card_pi] at hc
    simp at hc⟩
  exact ⟨by simp, hcenter, he, by decide, hcomm, hcard, hempty⟩

end CentralExtensions

/-! ### Section 3: Elementary arithmetic helpers for Sections 6 and 7 -/

section ArithmeticHelpers

private lemma exists_not_dvd_add_mul_finset {d j : ℕ} (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ d) :
    ∃ τ : ℕ, τ < ∏ p ∈ S, p ∧ ∀ p ∈ S, ¬ p ∣ j + d * τ := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert p S hpS ih =>
    have hp : p.Prime := (hS p (Finset.mem_insert_self p S)).1
    have hpd : ¬ p ∣ d := (hS p (Finset.mem_insert_self p S)).2
    have hS' : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ d := fun q hq ↦ hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨τ₀, hτ₀_lt, hτ₀_ndvd⟩ := ih hS'
    set M := ∏ q ∈ S, q
    have hpM : ¬ p ∣ M := by
      have hnot : ∀ (T : Finset ℕ), (∀ q ∈ T, q.Prime ∧ q ≠ p) → ¬ p ∣ ∏ q ∈ T, q := fun T ↦ by
        induction T using Finset.induction_on with
        | empty => intro _; simpa using hp.not_dvd_one
        | @insert q T hqT ihT =>
          intro hT hdvd
          rw [Finset.prod_insert hqT] at hdvd
          rcases hp.dvd_mul.mp hdvd with h1 | h2
          · exact (hT q (Finset.mem_insert_self q T)).2
              ((Nat.prime_dvd_prime_iff_eq hp (hT q (Finset.mem_insert_self q T)).1).mp h1).symm
          · exact ihT (fun r hr ↦ hT r (Finset.mem_insert_of_mem hr)) h2
      exact hnot S fun q hqS ↦ ⟨(hS' q hqS).1, fun heq ↦ hpS (heq ▸ hqS)⟩
    have hprod : ∏ q ∈ insert p S, q = p * M := Finset.prod_insert hpS
    by_cases hdiv : p ∣ j + d * τ₀
    · refine ⟨τ₀ + M, ?_, fun q hq ↦ ?_⟩
      · rw [hprod]; have := Nat.mul_le_mul_right M hp.two_le; omega
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · intro h
          rw [show j + d * (τ₀ + M) = (j + d * τ₀) + d * M by ring] at h
          rcases hp.dvd_mul.mp ((Nat.dvd_add_right hdiv).mp h) with h1 | h2
          · exact hpd h1
          · exact hpM h2
        · intro h
          rw [show j + d * (τ₀ + M) = (j + d * τ₀) + d * M by ring] at h
          exact hτ₀_ndvd q hqS ((Nat.dvd_add_left (dvd_mul_of_dvd_right
            (Finset.dvd_prod_of_mem _ hqS) d)).mp h)
    · refine ⟨τ₀, ?_, fun q hq ↦ ?_⟩
      · rw [hprod]; have := Nat.le_mul_of_pos_left M hp.pos; omega
      · rcases Finset.mem_insert.mp hq with rfl | hqS
        · exact hdiv
        · exact hτ₀_ndvd q hqS

/-- Elementary coprime lift: for `d ≥ 1`, `t ≥ 1`, and `Nat.Coprime j d`, there exists `τ < t`
such that `j + d * τ` is coprime to `d * t`. -/
theorem exists_coprime_add_mul {d t j : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) (hjd : Nat.Coprime j d) :
    ∃ τ : ℕ, τ < t ∧ Nat.Coprime (j + d * τ) (d * t) := by
  classical
  let S : Finset ℕ := t.primeFactors.filter (fun p ↦ ¬ p ∣ d)
  have hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ d := fun p hp ↦ by
    simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hp; exact ⟨hp.1.1, hp.2⟩
  obtain ⟨τ, hτ_lt, hτ_ndvd⟩ := exists_not_dvd_add_mul_finset (d := d) (j := j) S hS
  have hm_dvd : ∏ p ∈ S, p ∣ t := Finset.prod_primes_dvd t
    (fun p hp ↦ (hS p hp).1.prime) (fun p hp ↦ by
      simp only [S, Finset.mem_filter, Nat.mem_primeFactors] at hp; exact hp.1.2.1)
  refine ⟨τ, lt_of_lt_of_le hτ_lt (Nat.le_of_dvd (by omega) hm_dvd), ?_⟩
  rw [Nat.coprime_comm]
  refine Nat.coprime_of_dvd fun p hp hpd hpa ↦ ?_
  have hp_mem : p ∈ (d * t).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpd, Nat.ne_of_gt (Nat.mul_pos hd ht)⟩
  rw [Nat.primeFactors_mul (Nat.ne_of_gt hd) (Nat.ne_of_gt ht), Finset.mem_union] at hp_mem
  rcases hp_mem with hpd' | hpt'
  · have hpd0 : p ∣ d := (Nat.mem_primeFactors.mp hpd').2.1
    exact hp.not_dvd_one (hjd ▸ Nat.dvd_gcd
      ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpd0 τ)).mp hpa) hpd0)
  · by_cases hpd0 : p ∣ d
    · exact hp.not_dvd_one (hjd ▸ Nat.dvd_gcd
        ((Nat.dvd_add_left (dvd_mul_of_dvd_left hpd0 τ)).mp hpa) hpd0)
    · exact hτ_ndvd p (Finset.mem_filter.mpr ⟨hpt', hpd0⟩) hpa

private lemma natCard_sq_eq_one_zmod_mul {m n : ℕ} (h : m.Coprime n) :
    Nat.card { f : ZMod (m * n) // f ^ 2 = 1 } =
      Nat.card { f : ZMod m // f ^ 2 = 1 } * Nat.card { f : ZMod n // f ^ 2 = 1 } := by
  let e := ZMod.chineseRemainder h
  let eqv : { f : ZMod (m * n) // f ^ 2 = 1 } ≃
      { f : ZMod m // f ^ 2 = 1 } × { f : ZMod n // f ^ 2 = 1 } :=
    { toFun := fun ⟨f, hf⟩ ↦
        (⟨(e f).1, congrArg Prod.fst (by rw [← map_pow, hf, map_one] : (e f) ^ 2 = 1)⟩,
          ⟨(e f).2, congrArg Prod.snd (by rw [← map_pow, hf, map_one] : (e f) ^ 2 = 1)⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦
        ⟨e.symm (a, b), by
          rw [← map_pow, show (a, b) ^ 2 = (1 : ZMod m × ZMod n) from Prod.ext ha hb, map_one]⟩
      left_inv := fun ⟨f, _⟩ ↦ Subtype.ext (e.symm_apply_apply f)
      right_inv := fun ⟨⟨a, _⟩, ⟨b, _⟩⟩ ↦ by ext <;> simp [e.apply_symm_apply] }
  rw [Nat.card_congr eqv, Nat.card_prod]

private lemma natCard_sq_eq_one_zmod_odd_prime_pow {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 1 ≤ e) : Nat.card { f : ZMod (p ^ e) // f ^ 2 = 1 } = 2 := by
  have _ : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  have hpe_ge3 : 3 ≤ p ^ e :=
    (by have := hp.two_le; omega : 3 ≤ p).trans (Nat.le_self_pow (by omega) p)
  have h1_ne_m1 : (1 : ZMod (p ^ e)) ≠ -1 := fun h ↦ by
    have h2 : ((2 : ℕ) : ZMod (p ^ e)) = 0 := by
      have : (1 : ZMod (p ^ e)) + 1 = 0 := by
        calc (1 : ZMod (p ^ e)) + 1 = -1 + 1 := by nth_rw 1 [h]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using this
    exact absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 (p ^ e)).mp h2)) (by omega)
  have hiff : ∀ f : ZMod (p ^ e), f ^ 2 = 1 ↔ f ∈ ({1, -1} : Finset (ZMod (p ^ e))) := fun f ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hf ↦ ?_, by rintro (rfl | rfl) <;> norm_num⟩
    have hprod : (f - 1) * (f + 1) = 0 := by linear_combination hf
    let a : ℤ := (f.val : ℤ)
    have ha_eq : (a : ZMod (p ^ e)) = f := by simp [a]
    have hdvd : ((p ^ e : ℕ) : ℤ) ∣ (a - 1) * (a + 1) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rwa [ha_eq]
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpa : (p : ℤ) ∣ a - 1
    · have hpa' : ¬ (p : ℤ) ∣ a + 1 := fun h2 ↦ by
        have h2' : (p : ℤ) ∣ 2 := by
          simpa [show a + 1 - (a - 1) = (2 : ℤ) by ring] using dvd_sub h2 hpa
        have h2nat : p ∣ 2 := Int.ofNat_dvd.mp h2'
        have hle : p ≤ 2 := Nat.le_of_dvd Nat.two_pos h2nat
        have hge : 2 ≤ p := hp.two_le
        omega
      have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) (a + 1) := by
        rw [Nat.cast_pow]; exact IsCoprime.pow_left (hp_int.coprime_iff_not_dvd.mpr hpa')
      have h0 : ((a - 1 : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hcop.dvd_of_dvd_mul_right hdvd)
      push_cast at h0; rw [ha_eq] at h0; exact Or.inl (sub_eq_zero.mp h0)
    · have hcop : IsCoprime ((p ^ e : ℕ) : ℤ) (a - 1) := by
        rw [Nat.cast_pow]; exact IsCoprime.pow_left (hp_int.coprime_iff_not_dvd.mpr hpa)
      have h0 : ((a + 1 : ℤ) : ZMod (p ^ e)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hcop.dvd_of_dvd_mul_left hdvd)
      push_cast at h0; rw [ha_eq] at h0; exact Or.inr (eq_neg_of_add_eq_zero_left h0)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_pair h1_ne_m1]

private lemma natCard_sq_eq_one_zmod_two_pow (a : ℕ) :
    Nat.card { f : ZMod (2 ^ a) // f ^ 2 = 1 } =
      2 ^ (if 3 ≤ a then 2 else if 2 ≤ a then 1 else 0) := by
  match a with
  | 0 => rw [Nat.card_eq_fintype_card]; decide
  | 1 => rw [Nat.card_eq_fintype_card]; decide
  | 2 => rw [Nat.card_eq_fintype_card]; decide
  | a + 3 =>
    have _ : NeZero (2 ^ (a + 3)) := ⟨pow_ne_zero (a + 3) two_ne_zero⟩
    simp only [show 3 ≤ a + 3 by omega, ↓reduceIte]
    set n := a + 3
    let h : ZMod (2 ^ n) := (2 : ZMod (2 ^ n)) ^ (n - 1)
    have h_nat : h = ((2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by simp [h]
    have h2h : (2 : ZMod (2 ^ n)) * h = 0 := by
      have hmul : (2 : ZMod (2 ^ n)) * h = ((2 * 2 ^ (n - 1) : ℕ) : ZMod (2 ^ n)) := by
        rw [Nat.cast_mul, ← h_nat]; norm_num
      have h2eq : 2 * 2 ^ (n - 1) = 2 ^ n := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [hmul, h2eq]
      exact ZMod.natCast_self _
    have hh2 : h ^ 2 = 0 := by
      rw [h_nat, ← Nat.cast_pow, ← pow_mul]
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow 2 (by omega))
    have hhalf_ge4 : 4 ≤ 2 ^ (n - 1) := by
      have : 2 ^ 2 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega); omega
    have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    have hne0 : ∀ m : ℕ, 0 < m → m < 2 ^ n → (m : ZMod (2 ^ n)) ≠ 0 := fun m hp hl heq ↦
      absurd (Nat.le_of_dvd hp ((ZMod.natCast_eq_zero_iff m (2 ^ n)).mp heq)) (not_le.mpr hl)
    have h1_m1 : (1 : ZMod (2 ^ n)) ≠ -1 := fun heq ↦ hne0 2 (by omega) (by omega) <| by
      have h0 : (1 : ZMod (2 ^ n)) + 1 = 0 := by
        calc (1 : ZMod (2 ^ n)) + 1 = -1 + 1 := by nth_rw 1 [heq]
          _ = 0 := neg_add_cancel 1
      simpa [one_add_one_eq_two] using h0
    have hh_0 : h ≠ 0 := h_nat ▸ hne0 (2 ^ (n - 1)) (by omega) (by omega)
    have h1_1h : (1 : ZMod (2 ^ n)) ≠ 1 + h := fun heq ↦ hh_0 (by linear_combination -heq)
    have h1_m1h : (1 : ZMod (2 ^ n)) ≠ -1 + h := fun heq ↦
      hne0 (2 ^ (n - 1) - 2) (by omega) (by omega) <| by
        rw [Nat.cast_sub (by omega : 2 ≤ 2 ^ (n - 1)), ← h_nat]; linear_combination -heq
    have hm1_1h : (-1 : ZMod (2 ^ n)) ≠ 1 + h := fun heq ↦
      hne0 (2 ^ (n - 1) + 2) (by omega) (by omega) <| by
        rw [Nat.cast_add, ← h_nat]; linear_combination -heq
    have hm1_m1h : (-1 : ZMod (2 ^ n)) ≠ -1 + h := fun heq ↦ hh_0 (by linear_combination -heq)
    have h1h_m1h : (1 : ZMod (2 ^ n)) + h ≠ -1 + h := fun heq ↦ h1_m1 (by linear_combination heq)
    let S : Finset (ZMod (2 ^ n)) := {1, -1, 1 + h, -1 + h}
    have hiff : ∀ f : ZMod (2 ^ n), f ^ 2 = 1 ↔ f ∈ S := fun f ↦ by
      simp only [S, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun hf ↦ ?_, fun hS ↦ ?_⟩
      · have hprod : (f - 1) * (f + 1) = 0 := by linear_combination hf
        let k : ℤ := (f.val : ℤ)
        have hk_eq : (k : ZMod (2 ^ n)) = f := by simp [k]
        have hdvd : ((2 ^ n : ℕ) : ℤ) ∣ (k - 1) * (k + 1) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rwa [hk_eq]
        have hk_odd : ¬ (2 : ℤ) ∣ k := fun h2k ↦ by
          have h2pow : (2 : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := by
            exact_mod_cast dvd_pow_self 2 (by omega)
          have h2d : (2 : ℤ) ∣ (k - 1) * (k + 1) := h2pow.trans hdvd
          rcases Int.prime_two.dvd_mul.mp h2d with h1 | h1
          · have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h2k h1
            omega
          · have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h1 h2k
            omega
        obtain ⟨u, hu⟩ : ∃ u : ℤ, k - 1 = 2 * u := ⟨(k - 1) / 2, by omega⟩
        have hu1 : k + 1 = 2 * (u + 1) := by omega
        have hdvd_u : ((2 ^ (n - 2) : ℕ) : ℤ) ∣ u * (u + 1) := by
          have h4 : ((2 ^ n : ℕ) : ℤ) = 4 * ((2 ^ (n - 2) : ℕ) : ℤ) := by
            exact_mod_cast (show 2 ^ n = 4 * 2 ^ (n - 2) by
              calc 2 ^ n = 2 ^ (2 + (n - 2)) := by congr 1; omega
                _ = 4 * 2 ^ (n - 2) := by rw [pow_add]; norm_num)
          rw [hu, hu1, h4, show (2 * u) * (2 * (u + 1)) = 4 * (u * (u + 1)) by ring] at hdvd
          exact (mul_dvd_mul_iff_left (by norm_num : (4 : ℤ) ≠ 0)).mp hdvd
        have hpow2 : ((2 ^ (n - 1) : ℕ) : ℤ) = 2 * ((2 ^ (n - 2) : ℕ) : ℤ) := by
          exact_mod_cast (show 2 ^ (n - 1) = 2 * 2 ^ (n - 2) by
            rw [← pow_succ', show n - 2 + 1 = n - 1 by omega])
        have hcase : ((2 ^ (n - 1) : ℕ) : ℤ) ∣ k - 1 ∨ ((2 ^ (n - 1) : ℕ) : ℤ) ∣ k + 1 := by
          by_cases hev : (2 : ℤ) ∣ u
          · left; rw [hu, hpow2]; refine mul_dvd_mul_left 2 ?_
            have hnot2 : ¬ (2 : ℤ) ∣ u + 1 := fun h' ↦ by
              have : (2 : ℤ) ∣ 1 := by simpa using dvd_sub h' hev
              omega
            have hcop : IsCoprime ((2 ^ (n - 2) : ℕ) : ℤ) (u + 1) := by
              rw [Nat.cast_pow]
              exact IsCoprime.pow_left (Int.prime_two.coprime_iff_not_dvd.mpr hnot2)
            exact hcop.dvd_of_dvd_mul_right hdvd_u
          · right; rw [hu1, hpow2]; refine mul_dvd_mul_left 2 ?_
            have hcop : IsCoprime ((2 ^ (n - 2) : ℕ) : ℤ) u := by
              rw [Nat.cast_pow]
              exact IsCoprime.pow_left (Int.prime_two.coprime_iff_not_dvd.mpr hev)
            exact hcop.dvd_of_dvd_mul_left hdvd_u
        have hshift : ∀ (c : ZMod (2 ^ n)) (q : ℤ),
            c + h * (q : ZMod (2 ^ n)) = c ∨ c + h * (q : ZMod (2 ^ n)) = c + h := fun c q ↦ by
          rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
          · left; push_cast; linear_combination (r : ZMod (2 ^ n)) * h2h
          · right; push_cast; linear_combination (r : ZMod (2 ^ n)) * h2h
        rcases hcase with ⟨q, hq⟩ | ⟨q, hq⟩
        · have hk_val : f = 1 + h * (q : ZMod (2 ^ n)) := by
            have : k = 1 + ((2 ^ (n - 1) : ℕ) : ℤ) * q := by linarith
            rw [← hk_eq, this]; push_cast; rfl
          rcases hshift 1 q with hq0 | hq1
          · exact Or.inl (hk_val.trans hq0)
          · exact Or.inr (Or.inr (Or.inl (hk_val.trans hq1)))
        · have hk_val : f = -1 + h * (q : ZMod (2 ^ n)) := by
            have : k = -1 + ((2 ^ (n - 1) : ℕ) : ℤ) * q := by linarith
            rw [← hk_eq, this]; push_cast; rfl
          rcases hshift (-1) q with hq0 | hq1
          · exact Or.inr (Or.inl (hk_val.trans hq0))
          · exact Or.inr (Or.inr (Or.inr (hk_val.trans hq1)))
      · rcases hS with rfl | rfl | rfl | rfl
        · norm_num
        · norm_num
        · linear_combination h2h + hh2
        · linear_combination -h2h + hh2
    have hSc : S.card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair h1h_m1h]
      · simp [hm1_1h, hm1_m1h]
      · simp [h1_m1, h1_1h, h1_m1h]
    rw [Nat.card_congr (Equiv.subtypeEquivRight hiff), Nat.card_eq_fintype_card, Fintype.card_coe,
      hSc]
    norm_num

private lemma natCard_sq_eq_one_zmod_odd :
    ∀ m : ℕ, m ≠ 0 → Odd m →
      Nat.card { f : ZMod m // f ^ 2 = 1 } = 2 ^ m.primeFactors.card := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro hm0 hodd
    by_cases hm1 : m = 1
    · subst hm1
      simp only [Nat.primeFactors_one, Finset.card_empty, pow_zero]
      rw [Nat.card_eq_fintype_card]; decide
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ m := Nat.minFac_dvd m
      have hp2 : p ≠ 2 := fun h2 ↦ by obtain ⟨k, hk⟩ := hodd; rw [h2] at hp_dvd; omega
      set e := m.factorization p
      have he_pos : 1 ≤ e :=
        Nat.succ_le_of_lt (Nat.Prime.factorization_pos_of_dvd hp hm0 hp_dvd)
      set m' := m / p ^ e
      have hm_eq : m = p ^ e * m' := (Nat.mul_div_cancel' (Nat.ordProj_dvd m p)).symm
      have hcop : (p ^ e).Coprime m' := (Nat.coprime_ordCompl hp hm0).pow_left e
      have hm'_ne0 : m' ≠ 0 := fun h0 ↦ hm0 (by rw [hm_eq, h0, mul_zero])
      have hm'_odd : Odd m' := Nat.odd_iff.mpr <| by
        by_contra h
        have h2m : 2 ∣ m := hm_eq ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) (p ^ e)
        obtain ⟨k, hk⟩ := hodd; omega
      have hm'_lt : m' < m := by
        have hgt : 1 < p ^ e := one_lt_pow₀ hp.one_lt (by omega)
        calc m' = 1 * m' := (one_mul m').symm
          _ < p ^ e * m' := Nat.mul_lt_mul_of_pos_right hgt (Nat.pos_of_ne_zero hm'_ne0)
          _ = m := hm_eq.symm
      have hpf : m.primeFactors = insert p m'.primeFactors := by
        ext q
        simp only [Finset.mem_insert, Nat.mem_primeFactors, ne_eq, hm0, hm'_ne0, not_false_eq_true,
          and_true]
        refine ⟨fun ⟨hq, hqm⟩ ↦ ?_, ?_⟩
        · rw [hm_eq] at hqm
          rcases hq.dvd_mul.mp hqm with h1 | h2
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h1))
          · exact Or.inr ⟨hq, h2⟩
        · rintro (rfl | ⟨hq, hqm'⟩)
          · exact ⟨hp, hp_dvd⟩
          · exact ⟨hq, hm_eq ▸ dvd_mul_of_dvd_right hqm' (p ^ e)⟩
      have hp_not_mem : p ∉ m'.primeFactors := fun hmem ↦
        hp.not_dvd_one (hcop ▸ Nat.dvd_gcd (dvd_pow_self p (by omega))
          (Nat.mem_primeFactors.mp hmem).2.1)
      have hmul : Nat.card { f : ZMod m // f ^ 2 = 1 } =
          Nat.card { f : ZMod (p ^ e) // f ^ 2 = 1 } * Nat.card { f : ZMod m' // f ^ 2 = 1 } := by
        rw [hm_eq]; exact natCard_sq_eq_one_zmod_mul hcop
      rw [hmul, natCard_sq_eq_one_zmod_odd_prime_pow hp hp2 he_pos, ih m' hm'_lt hm'_ne0 hm'_odd,
        hpf, Finset.card_insert_of_notMem hp_not_mem, pow_succ']

/-- Exact count of square roots of unity in `ZMod t`: for any `t ≥ 1`, the number of solutions to
`f ^ 2 = 1` in `ZMod t` equals `2 ^ (r + s)`, where `r` is the number of distinct odd prime factors
of `t`, and `s = 2` if `8 ∣ t`, `s = 1` if `4 ∣ t` and `¬ 8 ∣ t`, and `s = 0` otherwise. -/
theorem card_sq_eq_one_zmod (t : ℕ) [NeZero t] :
    Fintype.card { f : ZMod t // f ^ 2 = 1 } =
      2 ^ ((t.primeFactors.filter (· ≠ 2)).card +
        if 8 ∣ t then 2 else if 4 ∣ t then 1 else 0) := by
  rw [← Nat.card_eq_fintype_card]
  set a := t.factorization 2
  set m := t / 2 ^ a
  have ht_eq : t = 2 ^ a * m := (Nat.mul_div_cancel' (Nat.ordProj_dvd t 2)).symm
  have hcop : (2 ^ a).Coprime m := (Nat.coprime_ordCompl Nat.prime_two (NeZero.ne t)).pow_left a
  have hm_ne0 : m ≠ 0 := fun h0 ↦ NeZero.ne t (by rw [ht_eq, h0, mul_zero])
  have hm_odd : Odd m := Nat.odd_iff.mpr <| by
    by_contra h
    have h2t : 2 ^ (a + 1) ∣ t := by
      rw [ht_eq, pow_succ]; exact mul_dvd_mul_left (2 ^ a) (Nat.dvd_of_mod_eq_zero (by omega))
    have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne t)).mp h2t
    omega
  have hpf_eq : t.primeFactors.filter (· ≠ 2) = m.primeFactors := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors, ne_eq, NeZero.ne t, hm_ne0,
      not_false_eq_true, and_true]
    refine ⟨fun ⟨⟨hp, hpt⟩, hp2⟩ ↦ ?_, fun ⟨hp, hpm⟩ ↦ ⟨⟨hp, ht_eq ▸ dvd_mul_of_dvd_right hpm _⟩,
      fun h2 ↦ by obtain ⟨k, hk⟩ := hm_odd; rw [h2] at hpm; omega⟩⟩
    rw [ht_eq] at hpt
    rcases hp.dvd_mul.mp hpt with h1 | h2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h1)) hp2
    · exact ⟨hp, h2⟩
  have h8_iff : 8 ∣ t ↔ 3 ≤ a := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num,
      Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne t)]
  have h4_iff : 4 ∣ t ↔ 2 ≤ a := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num,
      Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (NeZero.ne t)]
  have hmul : Nat.card { f : ZMod t // f ^ 2 = 1 } =
      Nat.card { f : ZMod (2 ^ a) // f ^ 2 = 1 } * Nat.card { f : ZMod m // f ^ 2 = 1 } := by
    rw [ht_eq]; exact natCard_sq_eq_one_zmod_mul hcop
  rw [hmul, natCard_sq_eq_one_zmod_two_pow a, natCard_sq_eq_one_zmod_odd m hm_ne0 hm_odd,
    ← hpf_eq, ← pow_add, add_comm]
  simp only [h8_iff, h4_iff]

end ArithmeticHelpers

end Papers.arxiv_2311_09666
