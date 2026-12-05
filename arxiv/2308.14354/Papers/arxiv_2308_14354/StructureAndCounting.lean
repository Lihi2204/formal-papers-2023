module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "Some remarks related to the
   density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$", arXiv:2308.14354,
   https://arxiv.org/abs/2308.14354v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14354.DerivedSet
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Structure of $Z_k$, Dichotomy, and Cardinality Formulas (`arXiv:2308.14354`)

Formalizes Section 3 and Propositions 3–4 of Martin Lind,
*Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$* (`arXiv:2308.14354`),
including the explicit parameterization of $Z_0$ and $Z_k$ ($k \ne 0$) via
$\mathcal{N} \subseteq (\mathbb{Z}/(q-1)\mathbb{Z})^\times$ (Theorem 9), the derived-set dichotomy
between $b^2 \not\equiv 1 \pmod{q}$ and $b^2 \equiv 1 \pmod{q}$ (Proposition 3), the exact
cardinality formulas $|Z_0| = (q-1)m_b(q)$ and $|Z_k| = \varphi(q-1) - m_b(q)$ (Proposition 4),
and the concrete benchmark evaluation at $b = 2, q = 13$ (Remarks 10 and 11).

## Main declarations

- `Papers.arxiv_2308_14354.solSet_zero_eq_image`: explicit CRT parameterization of $Z_0$
  (Theorem 9(1), eq. (17)).
- `Papers.arxiv_2308_14354.existsUnique_betaSol` / `Papers.arxiv_2308_14354.betaSol` /
  `Papers.arxiv_2308_14354.solSet_eq_image_of_ne_zero`: unique solution $\beta_k(\alpha)$ for
  $\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$ and explicit
  parameterization of $Z_k$ for $k \ne 0$ (Theorem 9(2), eqs. (18)–(20)).
- `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_dichotomy`: full dichotomy for
  $\mathcal{S}_{b,q}'$ (Proposition 3).
- `Papers.arxiv_2308_14354.card_solSet_zero` /
  `Papers.arxiv_2308_14354.card_solSet_of_ne_zero`: exact cardinalities of $Z_0$ and $Z_k$
  (Proposition 4, eqs. (6)–(7)).
- `Papers.arxiv_2308_14354.solSet_eight_two_thirteen_vals`: exact verification
  $Z_8 = \{19, 137, 155\}$ at $b = 2, q = 13$.

## Source correspondence

-  /  /  /  /
   (Section 3, Theorem 9, eqs. (17)–(20)): `solSet_zero_eq_image`,
  `existsUnique_betaSol`, `betaSol`, `solSet_eq_image_of_ne_zero`.
-  /  /  (Section 1, Proposition 3):
  `derivedSet_primePairSeqSet_dichotomy`.
-  /  /  (Section 1, Proposition 4, eqs. (6)–(7)):
  `card_solSet_zero`, `card_solSet_of_ne_zero`.
-  /  (Section 3, Remarks 10 and 11):
  `baseOrder_two_thirteen`, `normalUnitCount_two_thirteen`, `card_solSet_zero_two_thirteen`,
  `card_solSet_eight_two_thirteen`, `solSet_eight_two_thirteen_vals`.

## Formalization Notes

In Theorem 9(2) (Section 3, eq. (18)), $\beta_k(\alpha)$ is defined on
$(\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$ (matching eq. (19) and the body of
the proof), and Proposition 3(i) requires the standing coprimality assumption $\gcd(b, q) = 1$;
see `README.md#formalization-notes` and `Papers/arxiv_2308_14354/Errata.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2308_14354

/-! ### Characterization of $\mathcal{N}$ and Structure of $Z_0$ (Theorem 5(1)) -/

/-- For prime $q$ and $\gcd(b, q) = 1$, $(b : \mathbb{Z}/q\mathbb{Z})^{\alpha} = b$ holds
for $\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times$ if and only if $\alpha \in \mathcal{N}$. -/
theorem zmod_pow_eq_self_iff_mem_normalUnits {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] (α : (ZMod (q - 1))ˣ) :
    (b : ZMod q) ^ α.val.val = (b : ZMod q) ↔ α ∈ normalUnits b q hbq := by
  have : NeZero q := ⟨hq.ne_zero⟩
  set u := baseUnit b q hbq
  set δ := baseOrder b q hbq
  rw [mem_normalUnits_iff]
  by_cases hq2 : q = 2
  · subst hq2
    have hα_lt : α.val.val < 2 - 1 := ZMod.val_lt α.val
    have hα0 : α.val.val = 0 := by omega
    have hδ_dvd : orderOf (baseUnit b 2 hbq) ∣ 1 := by
      have hdvd : orderOf (baseUnit b 2 hbq) ∣ Fintype.card (ZMod 2)ˣ := orderOf_dvd_card
      rwa [ZMod.card_units_eq_totient, Nat.totient_two] at hdvd
    have hδ1 : baseOrder b 2 hbq = 1 := Nat.dvd_one.mp hδ_dvd
    have hb_odd : Odd b := Nat.coprime_two_right.mp hbq
    have hb2 : (b : ZMod 2) = 1 := by
      obtain ⟨m, rfl⟩ := hb_odd
      push_cast
      have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h2, zero_mul, zero_add]
    rw [hα0, pow_zero, hb2, hδ1]
    exact ⟨fun _ ↦ Nat.modEq_one, fun _ ↦ rfl⟩
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hα_pos : 1 ≤ α.val.val := by
      by_contra h0
      have hval0 : α.val.val = 0 := by omega
      have hcop : Nat.Coprime α.val.val (q - 1) :=
        (ZMod.isUnit_iff_coprime α.val.val (q - 1)).1 (by simp)
      rw [hval0, Nat.coprime_zero_left] at hcop
      omega
    have heq_u : (b : ZMod q) ^ α.val.val = (b : ZMod q) ↔ u ^ α.val.val = u := by
      rw [Units.ext_iff]
      simp [u]
    have hu_sub : u ^ α.val.val = u ↔ u ^ (α.val.val - 1) = 1 := by
      constructor
      · intro h
        apply mul_right_cancel (b := u)
        rw [← pow_succ, Nat.sub_add_cancel hα_pos, h, one_mul]
      · intro h
        calc
          u ^ α.val.val = u ^ (α.val.val - 1 + 1) := by rw [Nat.sub_add_cancel hα_pos]
          _ = u ^ (α.val.val - 1) * u := pow_succ _ _
          _ = 1 * u := by rw [h]
          _ = u := one_mul u
    rw [heq_u, hu_sub, orderOf_dvd_iff_pow_eq_one.symm]
    change δ ∣ α.val.val - 1 ↔ α.val.val ≡ 1 [MOD δ]
    constructor
    · rintro ⟨m, hm⟩
      have heq : α.val.val = 1 + δ * m := by omega
      rw [heq, Nat.ModEq, Nat.add_mul_mod_self_left]
    · intro hmod
      by_cases hδ1 : δ = 1
      · rw [hδ1]
        exact one_dvd _
      · have hδ_pos : 0 < δ := orderOf_pos u
        have hmod_rem : α.val.val % δ = 1 % δ := hmod
        rw [Nat.mod_eq_of_lt (by omega : 1 < δ)] at hmod_rem
        have hdvd_sub : δ ∣ α.val.val - (α.val.val % δ) := Nat.dvd_sub_mod α.val.val
        rwa [hmod_rem] at hdvd_sub

/-- For prime $q \ge 3$ and $\gcd(b, q) = 1$, $Z_0$ is the image of
$\mathcal{N} \times (\mathbb{Z}/q\mathbb{Z})^\times$ under the Chinese remainder map
$(\alpha, \beta) \mapsto \alpha q + \beta(q - 1) \pmod{q(q-1)}$. -/
theorem solSet_zero_eq_image {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q) (hq3 : 3 ≤ q)
    [NeZero q] [NeZero (q - 1)] [NeZero (q * (q - 1))] :
    solSet b q 0 =
      ((normalUnits b q hbq) ×ˢ (Finset.univ : Finset (ZMod q)ˣ)).image
        (fun p ↦ crtUnit q hq3 p.1 p.2) := by
  ext x
  simp only [mem_solSet_iff, zero_mul, zero_add, Finset.mem_image, Finset.mem_product,
    mem_normalUnits_iff, Finset.mem_univ, and_true]
  constructor
  · intro hx
    obtain ⟨⟨α, β⟩, hcrt, -⟩ := existsUnique_crtUnit hq3 x
    refine ⟨(α, β), ?_, hcrt⟩
    obtain ⟨hmod, _⟩ := crtUnit_val_modEq hq3 α β
    rw [hcrt] at hmod
    have hpow : (b : ZMod q) ^ α.val.val = (b : ZMod q) :=
      (zmod_pow_eq_of_modEq_sub_one hq hbq hmod).symm.trans hx
    exact (mem_normalUnits_iff).mp ((zmod_pow_eq_self_iff_mem_normalUnits hq hbq α).mp hpow)
  · rintro ⟨⟨α, β⟩, hα, rfl⟩
    obtain ⟨hmod, _⟩ := crtUnit_val_modEq hq3 α β
    rw [zmod_pow_eq_of_modEq_sub_one hq hbq hmod]
    exact (zmod_pow_eq_self_iff_mem_normalUnits hq hbq α).mpr ((mem_normalUnits_iff).mpr hα)

/-! ### Unique Parameter $\beta_k(\alpha)$ and Structure of $Z_k$ for $k \ne 0$ -/

/-- For prime $q$, $\gcd(b, q) = 1$, $k \in (\mathbb{Z}/q\mathbb{Z}) \setminus \{0\}$, and
$\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$, there exists a unique
$\beta \in (\mathbb{Z}/q\mathbb{Z})^\times$ satisfying
$b - k \beta \equiv b^{\alpha \bmod \delta} \pmod{q}$. -/
theorem existsUnique_betaSol {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] {k : ZMod q} (hk : k ≠ 0)
    {α : (ZMod (q - 1))ˣ} (hα : α ∉ normalUnits b q hbq) :
    ∃! β : (ZMod q)ˣ,
      (b : ZMod q) - k * β.val = (b : ZMod q) ^ (α.val.val % baseOrder b q hbq) := by
  have : Fact q.Prime := ⟨hq⟩
  set u := baseUnit b q hbq
  set δ := baseOrder b q hbq
  have hδ_pow : (b : ZMod q) ^ δ = 1 := by
    have hu_pow : u ^ δ = 1 := pow_orderOf_eq_one u
    simpa [u] using congrArg Units.val hu_pow
  have hpow_rem : (b : ZMod q) ^ (α.val.val % δ) = (b : ZMod q) ^ α.val.val := by
    conv_rhs => rw [← Nat.div_add_mod α.val.val δ]
    rw [pow_add, pow_mul, hδ_pow, one_pow, one_mul]
  have hpow_ne : (b : ZMod q) ^ (α.val.val % δ) ≠ (b : ZMod q) := by
    rw [hpow_rem]
    intro heq
    exact hα ((zmod_pow_eq_self_iff_mem_normalUnits hq hbq α).mp heq)
  have hβ_ne : ((b : ZMod q) - (b : ZMod q) ^ (α.val.val % δ)) * k⁻¹ ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hpow_ne.symm) (inv_ne_zero hk)
  let β : (ZMod q)ˣ := (Ne.isUnit hβ_ne).unit
  have hβ_eq : (b : ZMod q) - k * β.val = (b : ZMod q) ^ (α.val.val % δ) := by
    have hval : β.val = ((b : ZMod q) - (b : ZMod q) ^ (α.val.val % δ)) * k⁻¹ := rfl
    rw [hval]
    calc
      (b : ZMod q) - k * (((b : ZMod q) - (b : ZMod q) ^ (α.val.val % δ)) * k⁻¹) =
          (b : ZMod q) - (k * k⁻¹) * ((b : ZMod q) - (b : ZMod q) ^ (α.val.val % δ)) := by ring
      _ = (b : ZMod q) - 1 * ((b : ZMod q) - (b : ZMod q) ^ (α.val.val % δ)) := by
          rw [mul_inv_cancel₀ hk]
      _ = (b : ZMod q) ^ (α.val.val % δ) := by ring
  refine ⟨β, hβ_eq, ?_⟩
  intro β' hβ'
  ext
  have hmul : k * (β'.val - β.val) = 0 := by
    linear_combination -(hβ' - hβ_eq)
  rcases mul_eq_zero.mp hmul with hk0 | hdiff
  · exact False.elim (hk hk0)
  · exact sub_eq_zero.mp hdiff

/-- The unique unit $\beta_k(\alpha) \in (\mathbb{Z}/q\mathbb{Z})^\times$ solving
$b - k \beta \equiv b^{\alpha \bmod \delta} \pmod{q}$ for $k \ne 0$ and
$\alpha \notin \mathcal{N}$. -/
noncomputable def betaSol {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] {k : ZMod q} (hk : k ≠ 0)
    (α : (ZMod (q - 1))ˣ) (hα : α ∉ normalUnits b q hbq) : (ZMod q)ˣ :=
  Classical.choose (existsUnique_betaSol hq hbq hk hα)

lemma betaSol_spec {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] {k : ZMod q} (hk : k ≠ 0)
    (α : (ZMod (q - 1))ˣ) (hα : α ∉ normalUnits b q hbq) :
    (b : ZMod q) - k * (betaSol hq hbq hk α hα).val =
      (b : ZMod q) ^ (α.val.val % baseOrder b q hbq) :=
  (Classical.choose_spec (existsUnique_betaSol hq hbq hk hα)).1

lemma betaSol_unique {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] {k : ZMod q} (hk : k ≠ 0)
    (α : (ZMod (q - 1))ˣ) (hα : α ∉ normalUnits b q hbq) {β : (ZMod q)ˣ}
    (hβ : (b : ZMod q) - k * β.val = (b : ZMod q) ^ (α.val.val % baseOrder b q hbq)) :
    β = betaSol hq hbq hk α hα :=
  (Classical.choose_spec (existsUnique_betaSol hq hbq hk hα)).2 β hβ

/-- For prime $q \ge 3$, $\gcd(b, q) = 1$, and $k \ne 0$, $Z_k$ is the image of
$(\mathbb{Z}/(q-1)\mathbb{Z})^\times \setminus \mathcal{N}$ under
$\alpha \mapsto \alpha q + \beta_k(\alpha)(q - 1) \pmod{q(q-1)}$. -/
theorem solSet_eq_image_of_ne_zero {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q) (hq3 : 3 ≤ q)
    [NeZero (q - 1)] [NeZero (q * (q - 1))] {k : ZMod q} (hk : k ≠ 0) :
    solSet b q k =
      (Finset.univ \ normalUnits b q hbq).attach.image
        (fun α ↦ crtUnit q hq3 α.1 (betaSol hq hbq hk α.1 (Finset.mem_sdiff.mp α.2).2)) := by
  have : Fact q.Prime := ⟨hq⟩
  set u := baseUnit b q hbq
  set δ := baseOrder b q hbq
  have hδ_pow : (b : ZMod q) ^ δ = 1 := by
    have hu_pow : u ^ δ = 1 := pow_orderOf_eq_one u
    simpa [u] using congrArg Units.val hu_pow
  have hpow_rem : ∀ m : ℕ, (b : ZMod q) ^ (m % δ) = (b : ZMod q) ^ m := by
    intro m
    conv_rhs => rw [← Nat.div_add_mod m δ]
    rw [pow_add, pow_mul, hδ_pow, one_pow, one_mul]
  ext x
  simp only [mem_solSet_iff, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_sdiff, Finset.mem_univ]
  constructor
  · intro hx
    obtain ⟨⟨α, β⟩, hcrt, -⟩ := existsUnique_crtUnit hq3 x
    obtain ⟨hmod, hmodq⟩ := crtUnit_val_modEq hq3 α β
    rw [hcrt] at hmod hmodq
    have hα_not : α ∉ normalUnits b q hbq := by
      intro hmem
      have hpow_self : (b : ZMod q) ^ α.val.val = (b : ZMod q) :=
        (zmod_pow_eq_self_iff_mem_normalUnits hq hbq α).mpr hmem
      have hx_eq_b : (b : ZMod q) ^ x.val.val = (b : ZMod q) :=
        (zmod_pow_eq_of_modEq_sub_one hq hbq hmod).trans hpow_self
      have hkx0 : k * (x.val.val : ZMod q) = 0 := by
        linear_combination hx.symm.trans hx_eq_b
      rcases mul_eq_zero.mp hkx0 with hk0 | hx0
      · exact hk hk0
      · exact unit_natCast_zmod_ne_zero hq x hx0
    have hβ_eq : β = betaSol hq hbq hk α hα_not := by
      apply betaSol_unique hq hbq hk α hα_not
      have h1 : (b : ZMod q) ^ x.val.val = (b : ZMod q) ^ (α.val.val % δ) :=
        (zmod_pow_eq_of_modEq_sub_one hq hbq hmod).trans (hpow_rem α.val.val).symm
      rw [← h1, hx, hmodq]
      ring
    refine ⟨α, hα_not, ?_⟩
    rw [← hβ_eq, hcrt]
  · rintro ⟨α, hα_not, rfl⟩
    obtain ⟨hmod, hmodq⟩ := crtUnit_val_modEq hq3 α (betaSol hq hbq hk α hα_not)
    calc
      (b : ZMod q) ^ (crtUnit q hq3 α (betaSol hq hbq hk α hα_not)).val.val =
          (b : ZMod q) ^ α.val.val := zmod_pow_eq_of_modEq_sub_one hq hbq hmod
      _ = (b : ZMod q) ^ (α.val.val % δ) := (hpow_rem α.val.val).symm
      _ = (b : ZMod q) - k * (betaSol hq hbq hk α hα_not).val :=
          (betaSol_spec hq hbq hk α hα_not).symm
      _ = k * (-(betaSol hq hbq hk α hα_not).val) + (b : ZMod q) := by ring
      _ = k * ((crtUnit q hq3 α (betaSol hq hbq hk α hα_not)).val.val : ZMod q) +
            (b : ZMod q) := by rw [← hmodq]

/-! ### Cardinalities of $Z_0$ and $Z_k$ -/

private lemma normalUnits_two_eq_univ {b : ℕ} (hbq : b.Coprime 2) :
    normalUnits b 2 hbq = Finset.univ := by
  ext α
  simp only [mem_normalUnits_iff, Finset.mem_univ, iff_true]
  have hα_lt : α.val.val < 2 - 1 := ZMod.val_lt α.val
  have hα0 : α.val.val = 0 := by omega
  have hδ1 : baseOrder b 2 hbq = 1 := by
    have hdvd : orderOf (baseUnit b 2 hbq) ∣ Fintype.card (ZMod 2)ˣ := orderOf_dvd_card
    rw [ZMod.card_units_eq_totient, Nat.totient_two] at hdvd
    exact Nat.dvd_one.mp hdvd
  rw [hα0, hδ1]
  exact Nat.modEq_one

/-- For every prime $q$ and $\gcd(b, q) = 1$, $|Z_0| = (q - 1) m_b(q)$. -/
theorem card_solSet_zero {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero q] [NeZero (q - 1)] [NeZero (q * (q - 1))] :
    (solSet b q 0).card = (q - 1) * normalUnitCount b q hbq := by
  by_cases hq2 : q = 2
  · subst hq2
    have huniv : solSet b 2 0 = Finset.univ := by
      ext x
      simp only [mem_solSet_iff, zero_mul, zero_add, Finset.mem_univ, iff_true]
      have hx_lt : x.val.val < 2 * (2 - 1) := ZMod.val_lt x.val
      have hx_le : x.val.val ≤ 1 := by norm_num at hx_lt; omega
      have hb_odd : Odd b := Nat.coprime_two_right.mp hbq
      obtain ⟨m, rfl⟩ := hb_odd
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx_le with hx0 | hx1
      · rw [hx0, pow_zero]
        push_cast
        have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [h2, zero_mul, zero_add]
      · rw [hx1, pow_one]
    rw [huniv, normalUnitCount_def, normalUnits_two_eq_univ hbq, Finset.card_univ,
      Finset.card_univ, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
    norm_num
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    rw [solSet_zero_eq_image hq hbq hq3, Finset.card_image_of_injective _ (crtUnit_injective hq3),
      Finset.card_product, Finset.card_univ, ZMod.card_units_eq_totient,
      Nat.totient_prime hq, normalUnitCount_def, mul_comm]

/-- For every prime $q$, $\gcd(b, q) = 1$, and $k \in (\mathbb{Z}/q\mathbb{Z}) \setminus \{0\}$,
$|Z_k| = \varphi(q - 1) - m_b(q)$. -/
theorem card_solSet_of_ne_zero {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    [NeZero (q - 1)] [NeZero (q * (q - 1))] {k : ZMod q} (hk : k ≠ 0) :
    (solSet b q k).card = (q - 1).totient - normalUnitCount b q hbq := by
  by_cases hq2 : q = 2
  · subst hq2
    have hk_lt : k.val < 2 := ZMod.val_lt k
    have hk_ne0 : k.val ≠ 0 := by
      intro h0
      apply hk
      rw [← ZMod.natCast_zmod_val k, h0, Nat.cast_zero]
    have hk_val1 : k.val = 1 := by omega
    have hk1 : k = 1 := by rw [← ZMod.natCast_zmod_val k, hk_val1, Nat.cast_one]
    have hemp : solSet b 2 k = ∅ := by
      rw [hk1]
      ext x
      simp only [mem_solSet_iff, one_mul, Finset.notMem_empty, iff_false]
      have hx_lt : x.val.val < 2 * (2 - 1) := ZMod.val_lt x.val
      have hx_le : x.val.val ≤ 1 := by norm_num at hx_lt; omega
      have hb_odd : Odd b := Nat.coprime_two_right.mp hbq
      obtain ⟨m, rfl⟩ := hb_odd
      have hb2 : ((2 * m + 1 : ℕ) : ZMod 2) = 1 := by
        push_cast
        have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
        rw [h2, zero_mul, zero_add]
      rw [hb2]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx_le with hx0 | hx1
      · have hux : IsUnit (x.val.val : ZMod (2 * (2 - 1))) := by simpa using x.isUnit
        have hcop : Nat.Coprime x.val.val (2 * (2 - 1)) :=
          (ZMod.isUnit_iff_coprime x.val.val (2 * (2 - 1))).1 hux
        rw [hx0] at hcop
        norm_num at hcop
      · rw [hx1, pow_one, Nat.cast_one]
        decide
    rw [hemp, Finset.card_empty, normalUnitCount_def, normalUnits_two_eq_univ hbq,
      Finset.card_univ, ZMod.card_units_eq_totient, Nat.sub_self]
  · have hq3 : 3 ≤ q := by have := hq.two_le; omega
    have hinj : Function.Injective
        (fun α : {α // α ∈ Finset.univ \ normalUnits b q hbq} ↦
          crtUnit q hq3 α.1 (betaSol hq hbq hk α.1 (Finset.mem_sdiff.mp α.2).2)) := by
      intro α₁ α₂ h
      have hp :
          (α₁.1, betaSol hq hbq hk α₁.1 (Finset.mem_sdiff.mp α₁.2).2) =
            (α₂.1, betaSol hq hbq hk α₂.1 (Finset.mem_sdiff.mp α₂.2).2) :=
        crtUnit_injective hq3 h
      exact Subtype.ext (congrArg Prod.fst hp)
    rw [solSet_eq_image_of_ne_zero hq hbq hq3 hk, Finset.card_image_of_injective _ hinj,
      Finset.card_attach, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      ZMod.card_units_eq_totient, normalUnitCount_def]

/-! ### Dichotomy for $\mathcal{S}_{b,q}'$ -/

/-- Dichotomy for the derived set $\mathcal{S}_{b,q}'$ when $b \ge 2$, $q$ is prime, and
$\gcd(b, q) = 1$:
1. If $b^2 \not\equiv 1 \pmod{q}$, then $\mathcal{S}_{b,q}' = \{k/q : 0 \le k < q\}$.
2. If $b^2 \equiv 1 \pmod{q}$, then $\mathcal{S}_{b,q}' = \{0\}$. -/
theorem derivedSet_primePairSeqSet_dichotomy {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hbq : b.Coprime q) :
    ((b ^ 2 : ZMod q) ≠ 1 → derivedSet (primePairSeqSet b q) = limitRationalSet q) ∧
      ((b ^ 2 : ZMod q) = 1 → derivedSet (primePairSeqSet b q) = {0}) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero (q - 1) := ⟨by have := hq.two_le; omega⟩
  have : NeZero (q * (q - 1)) := ⟨Nat.mul_ne_zero hq.ne_zero (by have := hq.two_le; omega)⟩
  constructor
  · intro hb2
    have hq3 : 3 ≤ q := by
      by_contra hlt
      have hq2 : q = 2 := by have := hq.two_le; omega
      subst hq2
      apply hb2
      have hb_odd : Odd b := Nat.coprime_two_right.mp hbq
      obtain ⟨m, rfl⟩ := hb_odd
      push_cast
      have h2 : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      rw [h2, zero_mul, zero_add, one_pow]
    set u := baseUnit b q hbq
    set δ := baseOrder b q hbq
    have hδ_gt : 2 < δ := two_lt_baseOrder_of_sq_ne_one hq hbq hb2
    have hδ_dvd : δ ∣ q - 1 := by
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
    have hq2_cop : Nat.Coprime (q - 2) (q - 1) := by
      have hsum : (q - 2) + 1 = q - 1 := by omega
      rw [← hsum]
      exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (q - 2))).symm
    let α₀ : (ZMod (q - 1))ˣ := ZMod.unitOfCoprime (q - 2) hq2_cop
    have hα₀_val : α₀.val.val = q - 2 := by
      change (ZMod.unitOfCoprime (q - 2) hq2_cop).val.val = q - 2
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.val_natCast_of_lt (by omega)
    have hα₀_not : α₀ ∉ normalUnits b q hbq := by
      rw [mem_normalUnits_iff, hα₀_val]
      intro hmod
      obtain ⟨N, hN⟩ := hδ_dvd
      have hN_pos : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · omega
        · exact hpos
      have hmod1 : (q - 2) % δ = 1 % δ := hmod
      rw [Nat.mod_eq_of_lt (by omega : 1 < δ)] at hmod1
      have hq2_eq : q - 2 = δ * (N - 1) + (δ - 1) := by
        have : δ * N = δ * (N - 1) + δ := by
          calc
            δ * N = δ * (N - 1 + 1) := by congr 1; omega
            _ = δ * (N - 1) + δ := by ring
        omega
      rw [hq2_eq, Nat.add_comm, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by omega : δ - 1 < δ)] at hmod1
      omega
    refine derivedSet_primePairSeqSet_eq_of_forall_nonempty hb hq hbq ?_
    intro k
    by_cases hk : k = 0
    · subst hk
      rw [solSet_zero_eq_image hq hbq hq3]
      refine ⟨crtUnit q hq3 1 1,
        Finset.mem_image.mpr ⟨(1, 1), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩
      · rw [mem_normalUnits_iff]
        have : Fact (1 < q - 1) := ⟨by omega⟩
        have h1 : (1 : (ZMod (q - 1))ˣ).val.val = 1 := ZMod.val_one (q - 1)
        rw [h1]
      · exact Finset.mem_univ _
    · rw [solSet_eq_image_of_ne_zero hq hbq hq3 hk]
      have hmem : α₀ ∈ Finset.univ \ normalUnits b q hbq :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hα₀_not⟩
      exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨α₀, hmem⟩)⟩
  · intro hb2
    set u := baseUnit b q hbq
    set δ := baseOrder b q hbq
    have hu2 : u ^ 2 = 1 := by
      ext
      simpa [u] using hb2
    have hδ_dvd2 : δ ∣ 2 := orderOf_dvd_of_pow_eq_one hu2
    have hnorm_all : normalUnits b q hbq = Finset.univ := by
      ext α
      simp only [mem_normalUnits_iff, Finset.mem_univ, iff_true]
      by_cases hq2 : q = 2
      · subst hq2
        have hα_lt : α.val.val < 2 - 1 := ZMod.val_lt α.val
        have hα0 : α.val.val = 0 := by omega
        have hδ1 : baseOrder b 2 hbq = 1 := by
          have hdvd : orderOf (baseUnit b 2 hbq) ∣ Fintype.card (ZMod 2)ˣ := orderOf_dvd_card
          rw [ZMod.card_units_eq_totient, Nat.totient_two] at hdvd
          exact Nat.dvd_one.mp hdvd
        rw [hα0, hδ1]
        exact Nat.modEq_one
      · have hq3 : 3 ≤ q := by have := hq.two_le; omega
        have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have h2_dvd : 2 ∣ q - 1 := Even.two_dvd (Nat.Odd.sub_odd hq_odd odd_one)
        have hα_cop2 : Nat.Coprime α.val.val 2 :=
          Nat.Coprime.coprime_dvd_right h2_dvd
            ((ZMod.isUnit_iff_coprime α.val.val (q - 1)).1 (by simp))
        have hα_mod2 : α.val.val ≡ 1 [MOD 2] :=
          Nat.odd_iff.mp (Nat.coprime_two_right.mp hα_cop2)
        exact hα_mod2.of_dvd hδ_dvd2
    have hcard0 : (solSet b q 0).card = (Finset.univ : Finset (ZMod (q * (q - 1)))ˣ).card := by
      rw [card_solSet_zero hq hbq, normalUnitCount_def, hnorm_all, Finset.card_univ,
        Finset.card_univ, ZMod.card_units_eq_totient, ZMod.card_units_eq_totient]
      have hcop_q : Nat.Coprime q (q - 1) := by
        have hsum : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
        rw [← hsum]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (q - 1))
      rw [Nat.totient_mul hcop_q, Nat.totient_prime hq]
    have hsol0_univ : solSet b q 0 = Finset.univ :=
      Finset.eq_univ_of_card _ hcard0
    ext l
    rw [mem_derivedSet, accPt_iff_nhds, Set.mem_singleton_iff]
    constructor
    · intro hl
      have hseq : ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧
          dist (((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) l < 1 / (n + 1 : ℝ) ∧
          ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ) ≠ l := by
        intro n
        have hball : Metric.ball l (1 / (n + 1 : ℝ)) ∈ nhds l :=
          Metric.ball_mem_nhds l (by positivity)
        obtain ⟨s, ⟨hs_ball, hs_mem⟩, hs_ne⟩ := hl _ hball
        obtain ⟨p, hp, rfl⟩ := hs_mem
        exact ⟨p, hp, hs_ball, hs_ne⟩
      choose p hp_prime hp_dist hp_ne using hseq
      let M := max q (b ^ q)
      have hfin_M : {n : ℕ | p n ≤ M}.Finite := by
        by_contra hinf
        obtain ⟨n₀, _, hn₀_eq⟩ := eq_of_frequently_prime_le p hp_dist M hinf
        exact hp_ne n₀ hn₀_eq
      obtain ⟨N₀, hN₀⟩ := hfin_M.bddAbove
      have hp_gt : ∀ n ≥ N₀ + 1, M < p n := by
        intro n hn
        by_contra hle
        simp only [not_lt] at hle
        have : n ≤ N₀ := hN₀ hle
        omega
      have hcop_tail : ∀ n : ℕ, Nat.Coprime (p (n + (N₀ + 1))) (q * (q - 1)) := by
        intro n
        have hgt : max q (b ^ q) < p (n + (N₀ + 1)) := hp_gt _ (by omega)
        have hgt_q : q < p (n + (N₀ + 1)) := lt_of_le_of_lt (le_max_left _ _) hgt
        refine Nat.Coprime.mul_right ?_ ?_
        · rw [(hp_prime _).coprime_iff_not_dvd]
          intro hdvd
          have := Nat.le_of_dvd hq.pos hdvd
          omega
        · rw [(hp_prime _).coprime_iff_not_dvd]
          intro hdvd
          have := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
          omega
      let w : ℕ → (ZMod (q * (q - 1)))ˣ :=
        fun n ↦ ZMod.unitOfCoprime (p (n + (N₀ + 1))) (hcop_tail n)
      obtain ⟨x, hfib⟩ := Finite.exists_infinite_fiber w
      have hx0 : x ∈ solSet b q 0 := by
        rw [hsol0_univ]
        exact Finset.mem_univ x
      by_contra hne_zero
      set ε := dist l 0 / 2
      have hε : 0 < ε := half_pos (dist_pos.mpr hne_zero)
      obtain ⟨K, hK⟩ := exists_nat_gt ((b ^ q : ℝ) / ((q : ℝ) * ε))
      obtain ⟨K', hK'⟩ := exists_nat_gt (1 / ε)
      have hfin_K : {n : ℕ | p (n + (N₀ + 1)) ≤ K}.Finite := by
        have h1 : {m : ℕ | p m ≤ K}.Finite := by
          by_contra hinf
          obtain ⟨n₀, _, hn₀_eq⟩ := eq_of_frequently_prime_le p hp_dist K hinf
          exact hp_ne n₀ hn₀_eq
        exact h1.preimage (add_left_injective (N₀ + 1)).injOn
      have hfib_set : (w ⁻¹' {x}).Infinite := Set.infinite_coe_iff.mp hfib
      obtain ⟨n₁, hn₁_mem, hn₁_notK'⟩ :=
        ((hfib_set.sdiff hfin_K).sdiff (Set.finite_Iic K')).nonempty
      obtain ⟨hn₁_fib, hn₁_notK⟩ := hn₁_mem
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_Iic,
        not_le] at hn₁_fib hn₁_notK hn₁_notK'
      set m := n₁ + (N₀ + 1)
      have hpb : b ^ q < p m := lt_of_le_of_lt (le_max_right _ _) (hp_gt m (by omega))
      have hpmx : (p m : ZMod (q * (q - 1))) = x.val := by
        have := congrArg Units.val hn₁_fib
        simpa [w, m] using this
      have hdiv_eq := prime_pow_div_eq_of_mem_solSet hb hq hbq (hp_prime m) hpb hx0 hpmx
      simp only [ZMod.val_zero, Nat.cast_zero, zero_div, add_zero] at hdiv_eq
      have hbq_pos : (0 : ℝ) < (b ^ q : ℝ) := pow_pos (by norm_cast; omega) q
      have hdist_r : dist (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ)) 0 < ε := by
        have hqp_pos : (0 : ℝ) < ((q * p m : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (Nat.mul_pos hq.pos (hp_prime m).pos)
        rw [hdiv_eq, Real.dist_eq, sub_zero, abs_of_pos (div_pos hbq_pos hqp_pos)]
        have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
        have hK_pos : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
        have hpm_gt : (K : ℝ) < p m := Nat.cast_lt.mpr hn₁_notK
        calc
          (b ^ q : ℝ) / ((q * p m : ℕ) : ℝ) =
              (b ^ q : ℝ) / ((q : ℝ) * (p m : ℝ)) := by push_cast; rfl
          _ < (b ^ q : ℝ) / ((q : ℝ) * (K : ℝ)) :=
            div_lt_div_of_pos_left hbq_pos (by positivity)
              (mul_lt_mul_of_pos_left hpm_gt hq_pos)
          _ < ε := by
            rw [div_lt_iff₀ (by positivity)] at hK
            rw [div_lt_iff₀ (by positivity)]
            linarith
      have hdist_l : dist (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ)) l < ε := by
        have hK'_pos : (0 : ℝ) < K' := lt_trans (one_div_pos.mpr hε) hK'
        have hm_gt : (K' : ℝ) < (m : ℝ) + 1 := by
          have : (K' : ℝ) < n₁ := Nat.cast_lt.mpr hn₁_notK'
          have : (n₁ : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
          linarith
        have hinv_lt : 1 / ((m : ℝ) + 1) < ε := by
          have hmul' : 1 < (K' : ℝ) * ε := (div_lt_iff₀ hε).mp hK'
          calc
            1 / ((m : ℝ) + 1) < 1 / (K' : ℝ) := one_div_lt_one_div_of_lt hK'_pos hm_gt
            _ < ε := by rw [div_lt_iff₀ hK'_pos]; linarith
        exact lt_trans (hp_dist m) hinv_lt
      have htri := dist_triangle_left l 0
        (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ))
      have hε_def : ε = dist l 0 / 2 := rfl
      linarith
    · rintro rfl U hU
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have h1_mem : (1 : (ZMod (q * (q - 1)))ˣ) ∈ solSet b q 0 := by
        rw [hsol0_univ]
        exact Finset.mem_univ 1
      obtain ⟨N, hN⟩ := exists_nat_gt (max (b ^ q : ℝ) ((b ^ q : ℝ) / ((q : ℝ) * ε)))
      obtain ⟨p, hp_gt, hp_prime, hpx⟩ :=
        Nat.forall_exists_prime_gt_and_eq_mod (1 : (ZMod (q * (q - 1)))ˣ).isUnit N
      have hN_bq : (b ^ q : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
      have hpb : b ^ q < p := lt_trans (Nat.cast_lt.mp (by exact_mod_cast hN_bq)) hp_gt
      let s : ℝ := ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)
      have hs_eq : s = (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) := by
        have h1 := prime_pow_div_eq_of_mem_solSet hb hq hbq hp_prime hpb h1_mem hpx
        dsimp only [s]
        simpa using h1
      have hbq_pos : (0 : ℝ) < (b ^ q : ℝ) := pow_pos (by norm_cast; omega) q
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
      have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
      have hqp_pos : (0 : ℝ) < ((q * p : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hq.pos hp_prime.pos)
      have hs_pos : 0 < s := by
        rw [hs_eq]
        exact div_pos hbq_pos hqp_pos
      have hs_lt : s < ε := by
        rw [hs_eq]
        have hN_eps : (b ^ q : ℝ) / ((q : ℝ) * ε) < N := lt_of_le_of_lt (le_max_right _ _) hN
        have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN_eps
        have hp_gt_N : (N : ℝ) < p := Nat.cast_lt.mpr hp_gt
        calc
          (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) =
              (b ^ q : ℝ) / ((q : ℝ) * (p : ℝ)) := by push_cast; rfl
          _ < (b ^ q : ℝ) / ((q : ℝ) * (N : ℝ)) :=
            div_lt_div_of_pos_left hbq_pos (by positivity)
              (mul_lt_mul_of_pos_left hp_gt_N hq_pos)
          _ < ε := by
            rw [div_lt_iff₀ (by positivity)] at hN_eps
            rw [div_lt_iff₀ (by positivity)]
            linarith
      refine ⟨s, ⟨hball ?_, ⟨p, hp_prime, rfl⟩⟩, ne_of_gt hs_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact hs_lt

/-! ### Concrete Verification at $b = 2, q = 13$ -/

/-- For $b = 2$ and $q = 13$, $2$ is a primitive root modulo $13$, so $\delta = 12$. -/
theorem baseOrder_two_thirteen : baseOrder 2 13 (by decide) = 12 := by
  rw [baseOrder_def, orderOf_eq_iff (by norm_num)]
  refine ⟨?_, ?_⟩
  · decide
  · intro m hm_lt hm_pos
    interval_cases m <;> decide

/-- For $b = 2$ and $q = 13$, $m_2(13) = |\mathcal{N}| = 1$. -/
theorem normalUnitCount_two_thirteen : normalUnitCount 2 13 (by decide) = 1 := by
  rw [normalUnitCount_def]
  have hnorm : normalUnits 2 13 (by decide) = {1} := by
    ext α
    rw [mem_normalUnits_iff, baseOrder_two_thirteen, Finset.mem_singleton]
    revert α
    decide
  rw [hnorm, Finset.card_singleton]

/-- For $b = 2$ and $q = 13$, $|Z_0| = 12$. -/
theorem card_solSet_zero_two_thirteen : (solSet 2 13 0).card = 12 := by
  rw [card_solSet_zero (by decide) (by decide), normalUnitCount_two_thirteen]

/-- For $b = 2$ and $q = 13$, $|Z_8| = 3$. -/
theorem card_solSet_eight_two_thirteen : (solSet 2 13 8).card = 3 := by
  rw [card_solSet_of_ne_zero (by decide) (by decide) (by decide), normalUnitCount_two_thirteen]
  decide

private lemma solSet_image_val_subset {b q : ℕ} [NeZero (q * (q - 1))] {k : ZMod q}
    {T : Finset ℕ}
    (hT : ∀ n : ℕ, n < q * (q - 1) → Nat.Coprime n (q * (q - 1)) →
      (b : ZMod q) ^ n = k * (n : ZMod q) + (b : ZMod q) → n ∈ T) :
    (solSet b q k).image (fun x ↦ x.val.val) ⊆ T := by
  intro y hy
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
  refine hT x.val.val (ZMod.val_lt x.val) ?_ (mem_solSet_iff.mp hx)
  exact (ZMod.isUnit_iff_coprime x.val.val (q * (q - 1))).1 (by simp)

/-- For $b = 2$ and $q = 13$, the solution set $Z_8$ in $(\mathbb{Z}/156\mathbb{Z})^\times$
consists of $\{19, 137, 155\}$. -/
theorem solSet_eight_two_thirteen_vals :
    (solSet 2 13 8).image (fun x ↦ x.val.val) = {19, 137, 155} := by
  have hcard0 : ((solSet 2 13 8).image (fun x ↦ x.val.val)).card = 3 := by
    rw [Finset.card_image_of_injective _ (fun x y h ↦ Units.ext (ZMod.val_injective 156 h)),
      card_solSet_eight_two_thirteen]
  let T : Finset ℕ := (Finset.range 156).filter
    fun n ↦ (n % 2 ≠ 0 ∧ n % 3 ≠ 0 ∧ n % 13 ≠ 0) ∧ 2 ^ (n % 12) % 13 = (8 * n + 2) % 13
  have hT : T = {19, 137, 155} := by decide
  have hsub : (solSet 2 13 8).image (fun x ↦ x.val.val) ⊆ {19, 137, 155} := by
    rw [← hT]
    refine solSet_image_val_subset fun n hn hcop hz ↦ ?_
    simp only [T, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ⟨?_, ?_, ?_⟩, ?_⟩
    · have h2 : Nat.Coprime n 2 := hcop.coprime_dvd_right ⟨78, by norm_num⟩
      intro h0
      have hdvd : 2 ∣ Nat.gcd n 2 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 2)
      rw [h2.gcd_eq_one] at hdvd
      omega
    · have h3 : Nat.Coprime n 3 := hcop.coprime_dvd_right ⟨52, by norm_num⟩
      intro h0
      have hdvd : 3 ∣ Nat.gcd n 3 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 3)
      rw [h3.gcd_eq_one] at hdvd
      omega
    · have h13 : Nat.Coprime n 13 := hcop.coprime_dvd_right ⟨12, by norm_num⟩
      intro h0
      have hdvd : 13 ∣ Nat.gcd n 13 := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h0) (dvd_refl 13)
      rw [h13.gcd_eq_one] at hdvd
      omega
    · have hmod : 2 ^ n ≡ 8 * n + 2 [MOD 13] :=
        (ZMod.natCast_eq_natCast_iff _ _ 13).mp
          (by simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] using hz)
      have hpow : 2 ^ n % 13 = 2 ^ (n % 12) % 13 := by
        have h4096 : (2 ^ 12) ^ (n / 12) % 13 = 1 := by
          rw [Nat.pow_mod]
          norm_num
        conv_lhs => rw [← Nat.div_add_mod n 12]
        rw [pow_add, pow_mul, Nat.mul_mod, h4096, one_mul, Nat.mod_mod]
      rw [← hpow]
      exact hmod
  exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard0]; norm_num)

end Papers.arxiv_2308_14354
