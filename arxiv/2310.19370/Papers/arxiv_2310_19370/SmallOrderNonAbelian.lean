module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PGroup.CyclicMaximal
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2310_19370.SmallGroupModels
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Isomorphism Classifications of Small-Order Non-Abelian Groups

Isomorphism classifications for finite non-abelian groups of orders `4` (vacuous), `2 * p` (`6`,
`10`), `8`, `12`, `20`, and `30` under standard Lean axioms, plus helpers reused for order `24`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2310.19370»`:
* `mulEquivProdOfCentralizing`, `inf_eq_bot_of_coprime`, `mem_sup_and_natCard_of_le_normalizer`,
  `conjZPowersHom`, `dihedralMulEquivOfInvConj`, `quaternionMulEquivOfInvConj`,
  `quaternion_of_order_four_inv_action`.
* `isMulCommutative_of_natCard_eq_four`,
  `nonempty_mulEquiv_dihedralGroup_of_natCard_eq_two_mul_prime`,
  `nonempty_mulEquiv_of_natCard_eq_six`, `nonempty_mulEquiv_of_natCard_eq_ten`,
  `nonempty_mulEquiv_of_natCard_eq_eight`, `nonempty_mulEquiv_of_natCard_eq_twelve`,
  `nonempty_mulEquiv_of_natCard_eq_twenty`, `nonempty_mulEquiv_of_natCard_eq_thirty`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4 (order `4` exclusion and Cases 1–5, 7, lines 656–710, 806–815).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19370

private theorem zmod3_units_eq : ∀ u : (ZMod 3)ˣ, u = 1 ∨ u = -1 := by decide
private theorem zmod5_units_eq :
    ∀ u : (ZMod 5)ˣ, u = 1 ∨ u = -1 ∨ u = frobenius20Unit ∨ u = frobenius20Unit⁻¹ := by decide
private theorem zmod5_units_sq_eq_one : ∀ u : (ZMod 5)ˣ, u ^ 2 = 1 → u = 1 ∨ u = -1 := by decide
private theorem frobenius20Unit_pow_four : frobenius20Unit ^ 4 = 1 := by decide
private theorem zmod3_neg_one_pow_ten : (-1 : (ZMod 3)ˣ) ^ 10 = 1 := by decide

/-- A group in which every element has square `1` is commutative. -/
theorem isMulCommutative_of_forall_sq_eq_one {G : Type*} [Group G] (h : ∀ g : G, g ^ 2 = 1) :
    IsMulCommutative G := by
  have hinv : ∀ g : G, g⁻¹ = g := fun g ↦ inv_eq_of_mul_eq_one_right (by simpa [sq] using h g)
  exact ⟨⟨fun a b ↦ by rw [← hinv (a * b), mul_inv_rev, hinv b, hinv a]⟩⟩

/-- Transfer commutativity across a multiplicative equivalence `G ≃* H`. -/
theorem isMulCommutative_of_mulEquiv {G H : Type*} [Group G] [Group H] [IsMulCommutative H]
    (e : G ≃* H) : IsMulCommutative G :=
  ⟨⟨fun x y ↦ e.injective (by rw [map_mul, map_mul, mul_comm'])⟩⟩

/-- Subgroups of coprime `Nat.card` intersect trivially. -/
theorem inf_eq_bot_of_coprime {G : Type*} [Group G] (H K : Subgroup G)
    (hcop : Nat.Coprime (Nat.card H) (Nat.card K)) : H ⊓ K = ⊥ :=
  Subgroup.eq_bot_of_card_eq _ <| Nat.dvd_one.mp <| hcop.gcd_eq_one ▸
    Nat.dvd_gcd (Subgroup.card_dvd_of_le inf_le_left) (Subgroup.card_dvd_of_le inf_le_right)

/-- Distinct Sylow `p`-subgroups of prime cardinality `p` intersect trivially. -/
theorem prime_sylow_inf_eq_bot {G : Type*} [Group G] [Finite G] {p : ℕ} [hp : Fact p.Prime]
    {Q₁ Q₂ : Sylow p G} (h1 : Nat.card Q₁ = p) (h2 : Nat.card Q₂ = p) (hne : Q₁ ≠ Q₂) :
    Q₁.1 ⊓ Q₂.1 = ⊥ := by
  have hQ₁ : Nat.card ↥Q₁.1 = p := h1; have hQ₂ : Nat.card ↥Q₂.1 = p := h2
  rcases hp.out.eq_one_or_self_of_dvd _
      ((Subgroup.card_dvd_of_le (inf_le_left : Q₁.1 ⊓ Q₂.1 ≤ Q₁.1)).trans (dvd_of_eq hQ₁)) with
    hbot | hp'
  · exact Subgroup.eq_bot_of_card_eq _ hbot
  · exact absurd (Sylow.ext ((Subgroup.eq_of_le_of_card_ge inf_le_left
      (hQ₁.trans hp'.symm).le).symm.trans
      (Subgroup.eq_of_le_of_card_ge inf_le_right (hQ₂.trans hp'.symm).le))) hne

/-- Sylow `p`-subgroup cardinality, index, and Sylow count from `Nat.card G = p ^ k * m`. -/
theorem sylow_card_and_index {G : Type*} [Group G] [Finite G] {p k m : ℕ} [hp : Fact p.Prime]
    (P : Sylow p G) (hG : Nat.card G = p ^ k * m) (hndvd : ¬ p ∣ m) :
    Nat.card P = p ^ k ∧ P.index = m ∧ Nat.card (Sylow p G) ∣ m ∧
      Nat.card (Sylow p G) % p = 1 ∧ 0 < Nat.card (Sylow p G) := by
  have hmul : P.index * Nat.card P = p ^ k * m := P.1.index_mul_card.trans hG
  obtain ⟨r, hr⟩ := P.isPGroup.exists_card_eq
  have hle1 : r ≤ k := by
    by_contra hlt; push Not at hlt
    have hd := hr ▸ dvd_mul_of_dvd_right (pow_dvd_pow p hlt) P.index; rw [hmul, pow_succ] at hd
    exact hndvd ((mul_dvd_mul_iff_left (pow_pos hp.out.pos k).ne').mp
      (by simpa [mul_assoc] using hd))
  have hle2 : k ≤ r := by
    by_contra hlt; push Not at hlt
    have hd : p ^ (r + 1) ∣ p ^ k * m := dvd_mul_of_dvd_left (pow_dvd_pow p hlt) m
    rw [← hmul, hr, pow_succ, mul_comm P.index] at hd
    exact P.not_dvd_index ((mul_dvd_mul_iff_left (pow_pos hp.out.pos r).ne').mp
      (by simpa [mul_assoc] using hd))
  have hcardP : Nat.card P = p ^ k := hr.trans (congrArg (p ^ ·) (le_antisymm hle1 hle2))
  rw [hcardP, mul_comm P.index] at hmul
  have hidx : P.index = m := Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos k) hmul
  have hm1 : Nat.card (Sylow p G) % p = 1 % p := card_sylow_modEq_one p G
  rw [Nat.mod_eq_of_lt hp.out.one_lt] at hm1
  exact ⟨hcardP, hidx, hidx ▸ P.card_dvd_index, hm1, Nat.card_pos⟩

/-- Extract a normal prime-order cyclic generator from a unique Sylow `p`-subgroup of size `p`. -/
theorem exists_normal_zpowers_of_sylow_unique {G : Type*} [Group G] [Finite G] {p : ℕ}
    [Fact p.Prime] (P : Sylow p G) (hP_card : Nat.card P = p) (huniq : Nat.card (Sylow p G) = 1) :
    ∃ c : G, orderOf c = p ∧ Subgroup.zpowers c = P.1 ∧ (Subgroup.zpowers c).Normal := by
  have : Subsingleton (Sylow p G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := exists_prime_orderOf_dvd_card' (G := P) p (by rw [hP_card])
  have hc : orderOf c₀.1 = p := (Subgroup.orderOf_coe c₀).trans hc₀
  have hz_eq : Subgroup.zpowers c₀.1 = P.1 := Subgroup.eq_of_le_of_card_ge
    (Subgroup.zpowers_le.mpr c₀.2) (by rw [Nat.card_zpowers, hc, hP_card])
  exact ⟨c₀.1, hc, hz_eq, hz_eq.symm ▸ P.normal_of_subsingleton⟩

/-- Internal direct product `G ≃* H × N` for commuting disjoint subgroups (`|H| * |N| = |G|`). -/
noncomputable def mulEquivProdOfCentralizing {G : Type*} [Group G] [Finite G] (H N : Subgroup G)
    (hcomm : ∀ h ∈ H, ∀ n ∈ N, h * n = n * h) (hdisj : H ⊓ N = ⊥)
    (hcard : Nat.card H * Nat.card N = Nat.card G) : G ≃* H × N := by
  let φ : H × N →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1, map_one' := mul_one 1
      map_mul' := fun p q ↦ show (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = _ by
        calc (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = (p.1.1 * p.2.1) * (q.1.1 * q.2.1) := by rw [hcomm q.1.1 q.1.2 p.2.1 p.2.2]; group }
  have hinj : Function.Injective φ := (MonoidHom.ker_eq_bot_iff φ).mp <|
    (Subgroup.eq_bot_iff_forall _).mpr fun ⟨h, n⟩ hker ↦ by
      change h.1 * n.1 = 1 at hker
      have hm : h.1 ∈ H ⊓ N := ⟨h.2, (eq_inv_of_mul_eq_one_left hker).symm ▸ N.inv_mem n.2⟩
      rw [hdisj, Subgroup.mem_bot] at hm
      exact Prod.ext (Subtype.ext hm) (Subtype.ext (by simpa [hm] using hker))
  have := Fintype.ofFinite G; have := Fintype.ofFinite H; have := Fintype.ofFinite N
  exact (MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, by
    rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card, hcard]⟩)).symm

/-- Product decomposition and cardinality of `N ⊔ H` when `H ≤ Subgroup.normalizer (N : Set G)`. -/
theorem mem_sup_and_natCard_of_le_normalizer {G : Type*} [Group G] (N H : Subgroup G)
    (hnorm : H ≤ Subgroup.normalizer (N : Set G)) :
    (∀ g ∈ N ⊔ H, ∃ n ∈ N, ∃ h ∈ H, g = n * h) ∧
      (N ⊓ H = ⊥ → Nat.card ↥(N ⊔ H) = Nat.card N * Nat.card H) := by
  let S : Subgroup G :=
    { carrier := {g | ∃ n ∈ N, ∃ h ∈ H, g = n * h}
      one_mem' := ⟨1, N.one_mem, 1, H.one_mem, (mul_one 1).symm⟩
      mul_mem' := fun ⟨n₁, hn₁, h₁, hh₁, hq₁⟩ ⟨n₂, hn₂, h₂, hh₂, hq₂⟩ ↦
        ⟨n₁ * (h₁ * n₂ * h₁⁻¹),
          N.mul_mem hn₁ ((Subgroup.mem_normalizer_iff.mp (hnorm hh₁) n₂).mp hn₂),
          h₁ * h₂, H.mul_mem hh₁ hh₂, by rw [hq₁, hq₂]; group⟩
      inv_mem' := fun ⟨n, hn, h, hh, hq⟩ ↦
        ⟨h⁻¹ * n⁻¹ * (h⁻¹)⁻¹,
          (Subgroup.mem_normalizer_iff.mp ((Subgroup.normalizer _).inv_mem (hnorm hh)) n⁻¹).mp
            (N.inv_mem hn), h⁻¹, H.inv_mem hh, by rw [hq]; group⟩ }
  have hsup_eq : N ⊔ H = S := le_antisymm
    (sup_le (fun n hn ↦ ⟨n, hn, 1, H.one_mem, (mul_one n).symm⟩)
      (fun h hh ↦ ⟨1, N.one_mem, h, hh, (one_mul h).symm⟩))
    (by rintro _ ⟨n, hn, h, hh, rfl⟩
        exact (N ⊔ H).mul_mem ((le_sup_left : N ≤ N ⊔ H) hn) ((le_sup_right : H ≤ N ⊔ H) hh))
  have hmem_S : ∀ g ∈ N ⊔ H, ∃ n ∈ N, ∃ h ∈ H, g = n * h := fun g hg ↦ by rwa [hsup_eq] at hg
  refine ⟨hmem_S, fun hdisj ↦ ?_⟩
  let f : N × H → ↥(N ⊔ H) := fun p ↦ ⟨p.1.1 * p.2.1,
    (N ⊔ H).mul_mem ((le_sup_left : N ≤ N ⊔ H) p.1.2) ((le_sup_right : H ≤ N ⊔ H) p.2.2)⟩
  have hbij : Function.Bijective f := ⟨fun ⟨⟨n₁, hn₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨n₂, hn₂⟩, ⟨h₂, hh₂⟩⟩ heq ↦ by
    have hmul : n₁ * h₁ = n₂ * h₂ := congrArg Subtype.val heq
    have heq' : n₁⁻¹ * n₂ = h₁ * h₂⁻¹ := by
      calc n₁⁻¹ * n₂ = n₁⁻¹ * (n₂ * h₂) * h₂⁻¹ := by group
        _ = h₁ * h₂⁻¹ := by rw [← hmul]; group
    have hm : n₁⁻¹ * n₂ ∈ N ⊓ H :=
      ⟨N.mul_mem (N.inv_mem hn₁) hn₂, heq' ▸ H.mul_mem hh₁ (H.inv_mem hh₂)⟩
    rw [hdisj, Subgroup.mem_bot] at hm
    obtain rfl := eq_of_inv_mul_eq_one hm; obtain rfl := mul_left_cancel hmul; rfl,
    fun ⟨g, hg⟩ ↦ by obtain ⟨n, hn, h, hh, rfl⟩ := hmem_S g hg; exact ⟨⟨⟨n, hn⟩, ⟨h, hh⟩⟩, rfl⟩⟩
  exact (Nat.card_prod N H) ▸ (Nat.card_congr (Equiv.ofBijective f hbij)).symm

private theorem existsUnique_zmod_pow {G : Type*} [Group G] {m : ℕ} [NeZero m]
    {a x : G} (ha : orderOf a = m) (hx : x ∈ Subgroup.zpowers a) :
    ∃! u : ZMod m, x = a ^ u.val := by
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
  have hk_pow : a ^ k = a ^ (k : ZMod m).val := by
    rw [← zpow_natCast, zpow_eq_zpow_iff_modEq, ha, ← ZMod.intCast_eq_intCast_iff]; simp
  refine ⟨(k : ZMod m), hk_pow, fun v hv ↦ ?_⟩
  have hpow : a ^ (k : ZMod m).val = a ^ v.val := hk_pow.symm.trans hv
  rw [pow_eq_pow_iff_modEq, ha, Nat.ModEq,
    Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hpow
  exact (ZMod.val_injective m hpow).symm

/-- Conjugation character `G →* (ZMod m)ˣ` attached to a normal cyclic subgroup `⟨a⟩` (`1 < m`). -/
noncomputable def conjZPowersHom {G : Type*} [Group G] {m : ℕ} [NeZero m] (hm : 1 < m) {a : G}
    (ha : orderOf a = m) (hN : (Subgroup.zpowers a).Normal) : G →* (ZMod m)ˣ :=
  have huniq : ∀ g : G, ∃! u : ZMod m, g * a * g⁻¹ = a ^ u.val := fun g ↦
    existsUnique_zmod_pow ha (hN.conj_mem a (Subgroup.mem_zpowers a) g)
  MonoidHom.toHomUnits
    { toFun := fun g ↦ Classical.choose (huniq g).exists
      map_one' := (huniq 1).unique (Classical.choose_spec (huniq 1).exists)
        (by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm, pow_one, one_mul, inv_one, mul_one])
      map_mul' := fun g₁ g₂ ↦ by
        set u₁ := Classical.choose (huniq g₁).exists; set u₂ := Classical.choose (huniq g₂).exists
        have hu₁ : g₁ * a * g₁⁻¹ = a ^ u₁.val := Classical.choose_spec (huniq g₁).exists
        have hu₂ : g₂ * a * g₂⁻¹ = a ^ u₂.val := Classical.choose_spec (huniq g₂).exists
        have hmod : a ^ (u₁.val * u₂.val) = a ^ ((u₁.val * u₂.val) % m) := by
          have := (pow_mod_orderOf a (u₁.val * u₂.val)).symm; rwa [ha] at this
        refine (huniq (g₁ * g₂)).unique (Classical.choose_spec (huniq (g₁ * g₂)).exists) ?_
        calc (g₁ * g₂) * a * (g₁ * g₂)⁻¹ = g₁ * (g₂ * a * g₂⁻¹) * g₁⁻¹ := by group
          _ = (g₁ * a * g₁⁻¹) ^ u₂.val := by rw [hu₂]; exact map_pow (MulAut.conj g₁) a u₂.val
          _ = a ^ (u₁ * u₂).val := by rw [hu₁, ← pow_mul, hmod, ZMod.val_mul] }

/-- Defining conjugation equation for `conjZPowersHom`. -/
theorem conjZPowersHom_spec {G : Type*} [Group G] {m : ℕ} [NeZero m] (hm : 1 < m) {a : G}
    (ha : orderOf a = m) (hN : (Subgroup.zpowers a).Normal) (g : G) :
    g * a * g⁻¹ = a ^ (conjZPowersHom hm ha hN g : ZMod m).val :=
  Classical.choose_spec (existsUnique_zmod_pow ha (hN.conj_mem a (Subgroup.mem_zpowers a) g)).exists

/-- `conjZPowersHom` maps `g` to `1` if and only if `g` centralizes `a`. -/
@[simp]
theorem conjZPowersHom_eq_one_iff {G : Type*} [Group G] {m : ℕ} [NeZero m] (hm : 1 < m) {a : G}
    (ha : orderOf a = m) (hN : (Subgroup.zpowers a).Normal) {g : G} :
    conjZPowersHom hm ha hN g = 1 ↔ g * a * g⁻¹ = a := by
  have h1 : a = a ^ (1 : ZMod m).val := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm]; simp
  refine ⟨fun h ↦ by rw [conjZPowersHom_spec hm ha hN g, h, Units.val_one, ← h1], fun h ↦ ?_⟩
  have hspec := conjZPowersHom_spec hm ha hN g; rw [h] at hspec
  exact Units.ext ((existsUnique_zmod_pow ha (Subgroup.mem_zpowers a)).unique hspec h1)

/-- `conjZPowersHom` maps `g` to `-1` if and only if `g` inverts `a` (for `2 < m`). -/
@[simp]
theorem conjZPowersHom_eq_neg_one_iff {G : Type*} [Group G] {m : ℕ} [NeZero m] (hm : 2 < m)
    {a : G} (ha : orderOf a = m) (hN : (Subgroup.zpowers a).Normal) {g : G} :
    conjZPowersHom (by omega : 1 < m) ha hN g = -1 ↔ g * a * g⁻¹ = a⁻¹ := by
  have hpow_neg : a ^ (-1 : ZMod m).val = a⁻¹ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m); rw [ZMod.val_neg_one k]
    exact (inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', show k + 1 = k.succ from rfl, ← ha, pow_orderOf_eq_one])).symm
  refine ⟨fun h ↦ by
    rw [conjZPowersHom_spec (by omega) ha hN g, h, Units.val_neg, Units.val_one, hpow_neg],
    fun h ↦ ?_⟩
  have hspec := conjZPowersHom_spec (by omega : 1 < m) ha hN g; rw [h] at hspec
  exact Units.ext ((existsUnique_zmod_pow ha
    ((Subgroup.zpowers a).inv_mem (Subgroup.mem_zpowers a))).unique hspec hpow_neg.symm)

/-- If `G` is non-abelian and `H` is an abelian complement to a normal cyclic subgroup `⟨a⟩` of
coprime order `m`, then `H` acts non-trivially on `⟨a⟩` via `conjZPowersHom`. -/
theorem exists_conjZPowersHom_ne_one_of_not_comm {G : Type*} [Group G] [Finite G] {m : ℕ}
    [NeZero m] (hm : 1 < m) {a : G} (ha : orderOf a = m) (hN : (Subgroup.zpowers a).Normal)
    (H : Subgroup G) [IsMulCommutative H] (hcop : Nat.Coprime (Nat.card H) m)
    (hcard : Nat.card H * m = Nat.card G) (hnc : ¬ IsMulCommutative G) :
    ∃ h : H, conjZPowersHom hm ha hN h.1 ≠ 1 := by
  by_contra hall; push Not at hall
  have hcomm : ∀ h ∈ H, ∀ n ∈ Subgroup.zpowers a, h * n = n * h := fun h hh n hn ↦ by
    have hc1 : h * a * h⁻¹ = a := (conjZPowersHom_eq_one_iff hm ha hN).mp (hall ⟨h, hh⟩)
    have hha : Commute h a := show h * a = a * h by
      calc h * a = (h * a * h⁻¹) * h := by group
        _ = a * h := by rw [hc1]
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn; exact (hha.zpow_right k).eq
  exact hnc (isMulCommutative_of_mulEquiv (mulEquivProdOfCentralizing H (Subgroup.zpowers a) hcomm
    (inf_eq_bot_of_coprime _ _ (by rwa [Nat.card_zpowers, ha])) (by rwa [Nat.card_zpowers, ha])))

/-- Presentation isomorphism `G ≃* DihedralGroup n` (`2 < n`) from `r` of order `n` inverted by
an involution `s` inside a group of cardinality `2 * n`. -/
noncomputable def dihedralMulEquivOfInvConj {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : 2 < n) {r s : G} (hr : orderOf r = n) (hs : s * s = 1) (hs1 : s ≠ 1)
    (hconj : s * r * s⁻¹ = r⁻¹) (hcard : Nat.card G = 2 * n) : G ≃* DihedralGroup n := by
  have : NeZero n := ⟨by omega⟩; have : Fintype G := Fintype.ofFinite G
  have ht_sq : (s * r) * (s * r) = 1 := by
    calc (s * r) * (s * r) = s * (s * (s⁻¹ * r * s)) * r := by group
      _ = (s * s) * (s * r * s⁻¹) * r := by rw [inv_eq_of_mul_eq_one_right hs]; group
      _ = 1 := by rw [hs, hconj]; group
  have ht1 : s * r ≠ 1 := fun h1 ↦ by
    have hrs : r = s := by rw [← one_mul r, ← hs, mul_assoc, h1, mul_one]
    have hdvd2 : n ∣ 2 := hr ▸ orderOf_dvd_of_pow_eq_one (by rw [hrs, sq, hs])
    exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by omega)
  have hst_ord : orderOf (s * (s * r)) = n := by rwa [← mul_assoc, hs, one_mul]
  let φ : DihedralGroup n →* G := TauCeti.dihedralHom hs ht_sq (hst_ord ▸ pow_orderOf_eq_one _)
  exact (MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨TauCeti.dihedralHom_injective hs ht_sq hs1 ht1 hst_ord, by
      rw [DihedralGroup.card, ← Nat.card_eq_fintype_card, hcard]⟩)).symm

/-- Presentation isomorphism `G ≃* QuaternionGroup n` (`2 ≤ n`) from `c` of order `2 * n` and `x`
satisfying `x ^ 2 = c ^ n` and `x * c * x⁻¹ = c⁻¹` in a group of size `4 * n`. -/
noncomputable def quaternionMulEquivOfInvConj {G : Type*} [Group G] [Finite G] {n : ℕ}
    (hn : 2 ≤ n) {c x : G} (hc : orderOf c = 2 * n) (hx : x ^ 2 = c ^ n)
    (hconj : x * c * x⁻¹ = c⁻¹) (hcard : Nat.card G = 4 * n) : G ≃* QuaternionGroup n := by
  have : NeZero n := ⟨by omega⟩; have : Fintype G := Fintype.ofFinite G
  have hx_notMem : x ∉ Subgroup.zpowers c := fun hmem ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hinv : c = c⁻¹ := (show c ^ k * c * (c ^ k)⁻¹ = c by
      rw [((Commute.refl c).zpow_left k).eq, mul_inv_cancel_right]).symm.trans hconj
    have hc2 : c ^ 2 = 1 := by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel c
    have hdvd2 : 2 * n ∣ 2 := hc ▸ orderOf_dvd_of_pow_eq_one hc2
    exact absurd (Nat.le_of_dvd (by decide) hdvd2) (by omega)
  let φ : QuaternionGroup n →* G := QuaternionGroup.liftHom (hc ▸ pow_orderOf_eq_one c) hx hconj
  exact (MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨QuaternionGroup.liftHom_injective hc hx hconj hx_notMem, by
      rw [QuaternionGroup.card, ← Nat.card_eq_fintype_card, hcard]⟩)).symm

/-- Dicyclic/quaternion isomorphism `G ≃* QuaternionGroup p` (`Odd p`, `2 ≤ p`) when `x` of order
`4` inverts `c` of order `p` inside a group of cardinality `4 * p`. -/
noncomputable def quaternion_of_order_four_inv_action {G : Type*} [Group G] [Finite G] {p : ℕ}
    (hp_odd : Odd p) (hp2 : 2 ≤ p) {c x : G} (hc : orderOf c = p) (hx : orderOf x = 4)
    (hxc : x * c * x⁻¹ = c⁻¹) (hcard : Nat.card G = 4 * p) : G ≃* QuaternionGroup p := by
  have hx2_ord : orderOf (x ^ 2) = 2 := by rw [orderOf_pow' x (by decide : 2 ≠ 0), hx]; decide
  have hcx2 : Commute c (x ^ 2) := show c * x ^ 2 = x ^ 2 * c by
    have hx2c : x ^ 2 * c * (x ^ 2)⁻¹ = c := by
      calc x ^ 2 * c * (x ^ 2)⁻¹ = x * (x * c * x⁻¹) * x⁻¹ := by simp only [sq]; group
        _ = x * c⁻¹ * x⁻¹ := by rw [hxc]
        _ = (x * c * x⁻¹)⁻¹ := by group
        _ = c := by rw [hxc, inv_inv]
    calc c * x ^ 2 = (x ^ 2 * c * (x ^ 2)⁻¹) * x ^ 2 := by rw [hx2c]
      _ = x ^ 2 * c := by group
  have hr_ord : orderOf (c * x ^ 2) = 2 * p := by
    rw [hcx2.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hc, hx2_ord]; exact hp_odd.coprime_two_right), hc, hx2_ord, mul_comm]
  have hx4 : x ^ 4 = 1 := hx ▸ pow_orderOf_eq_one x
  have hr_pow : x ^ 2 = (c * x ^ 2) ^ p := by
    obtain ⟨k, rfl⟩ := hp_odd; have hcp : c ^ (2 * k + 1) = 1 := hc ▸ pow_orderOf_eq_one c
    rw [hcx2.mul_pow, hcp, one_mul, ← pow_mul, show 2 * (2 * k + 1) = 4 * k + 2 by ring,
      pow_add, pow_mul, hx4, one_pow, one_mul]
  have hconj_r : x * (c * x ^ 2) * x⁻¹ = (c * x ^ 2)⁻¹ := by
    calc x * (c * x ^ 2) * x⁻¹ = (x * c * x⁻¹) * x ^ 2 := by group
      _ = c⁻¹ * (x ^ 2)⁻¹ := by
        rw [hxc, inv_eq_of_mul_eq_one_right (show x ^ 2 * x ^ 2 = 1 by rw [← pow_add, hx4])]
      _ = (c * x ^ 2)⁻¹ := by rw [← mul_inv_rev, hcx2.eq]
  exact quaternionMulEquivOfInvConj hp2 hr_ord hr_pow hconj_r hcard

private theorem dihedral_of_kleinFour_action {G : Type*} [Group G] [Finite G] {p : ℕ}
    [NeZero p] (hp_odd : Odd p) (hp_gt2 : 2 < p) {c : G} (hc : orderOf c = p)
    (hN : (Subgroup.zpowers c).Normal) (P₂ : Subgroup G) (hP₂_card : Nat.card P₂ = 4)
    (hP₂_exp : ∀ y : P₂, y ^ 2 = 1) (hcard : Nat.card G = 4 * p) (hnc : ¬ IsMulCommutative G)
    (hu_pm : ∀ u : (ZMod p)ˣ, u ^ 2 = 1 → u = 1 ∨ u = -1) :
    Nonempty (G ≃* DihedralGroup (2 * p)) := by
  let φ : P₂ →* (ZMod p)ˣ := (conjZPowersHom (by omega : 1 < p) hc hN).comp P₂.subtype
  have : IsMulCommutative P₂ := isMulCommutative_of_forall_sq_eq_one hP₂_exp
  obtain ⟨s, hs_ne1⟩ := exists_conjZPowersHom_ne_one_of_not_comm (by omega : 1 < p) hc hN P₂
    (by rw [hP₂_card]; exact hp_odd.coprime_two_left.pow_left 2) (by rw [hP₂_card, hcard]) hnc
  have hs_pm : φ s = -1 :=
    (hu_pm (φ s) (by rw [← map_pow, hP₂_exp s, map_one])).resolve_left hs_ne1
  have hrange_card : Nat.card φ.range = 2 := by
    have hsub : (φ.range : Set (ZMod p)ˣ) = {1, -1} := by
      ext u; simp only [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨y, hy⟩ ↦ hy ▸ hu_pm (φ y) (by rw [← map_pow, hP₂_exp y, map_one]), ?_⟩
      rintro (rfl | rfl); exacts [φ.range.one_mem, ⟨s, hs_pm⟩]
    calc Nat.card φ.range = ({1, -1} : Set (ZMod p)ˣ).ncard := by
          change Nat.card (φ.range : Set (ZMod p)ˣ) = _; rw [hsub, Nat.card_coe_set_eq]
      _ = 2 := Set.ncard_pair fun heq ↦ hs_ne1 (hs_pm.trans heq.symm)
  have hker_card : Nat.card φ.ker = 2 := by
    have h := φ.ker.index_mul_card; rw [Subgroup.index_ker, hrange_card, hP₂_card] at h; omega
  have : Nontrivial φ.ker := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z, hz_ne1⟩ := exists_ne (1 : φ.ker)
  have hz_sq : z.1.1 ^ 2 = 1 := by simpa [Subgroup.coe_pow] using congrArg Subtype.val (hP₂_exp z.1)
  have hz_ord : orderOf z.1.1 = 2 :=
    (Nat.prime_two.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hz_sq)).resolve_left
      fun h ↦ hz_ne1 (Subtype.ext (Subtype.ext (orderOf_eq_one_iff.mp h)))
  have hz_conj : z.1.1 * c * z.1.1⁻¹ = c := (conjZPowersHom_eq_one_iff (by omega) hc hN).mp z.2
  have hcz : Commute c z.1.1 := show c * z.1.1 = z.1.1 * c by
    calc c * z.1.1 = (z.1.1 * c * z.1.1⁻¹) * z.1.1 := by rw [hz_conj]
      _ = z.1.1 * c := by group
  have hr_ord : orderOf (c * z.1.1) = 2 * p := by
    rw [hcz.orderOf_mul_eq_mul_orderOf_of_coprime
      (by rw [hc, hz_ord]; exact hp_odd.coprime_two_right), hc, hz_ord, mul_comm]
  have hs_sq : s.1 * s.1 = 1 := by
    simpa [sq, Subgroup.coe_pow] using congrArg Subtype.val (hP₂_exp s)
  have hs1 : s.1 ≠ 1 := fun h1 ↦ hs_ne1 (by rw [show s = 1 from Subtype.ext h1]; exact map_one φ)
  have hs_conj : s.1 * c * s.1⁻¹ = c⁻¹ := (conjZPowersHom_eq_neg_one_iff hp_gt2 hc hN).mp hs_pm
  have hsz : s.1 * z.1.1 = z.1.1 * s.1 := congrArg Subtype.val (mul_comm' s z.1)
  have hz_inv : (z.1.1)⁻¹ = z.1.1 := inv_eq_of_mul_eq_one_right (by simpa [sq] using hz_sq)
  have hconj_r : s.1 * (c * z.1.1) * s.1⁻¹ = (c * z.1.1)⁻¹ := by
    calc s.1 * (c * z.1.1) * s.1⁻¹ = (s.1 * c * s.1⁻¹) * (s.1 * z.1.1 * s.1⁻¹) := by group
      _ = c⁻¹ * (z.1.1)⁻¹ := by rw [hs_conj, hsz, mul_inv_cancel_right, hz_inv]
      _ = (c * z.1.1)⁻¹ := by rw [← mul_inv_rev, hcz.eq]
  exact ⟨dihedralMulEquivOfInvConj (by omega : 2 < 2 * p) hr_ord hs_sq hs1 hconj_r (by omega)⟩

/-- Structural dichotomy for groups of order `4`: cyclic of order `4` or exponent dividing `2`. -/
theorem order_four_dichotomy {G : Type*} [Group G] [Finite G] (hcard : Nat.card G = 4) :
    (∃ x : G, orderOf x = 4 ∧ Subgroup.zpowers x = ⊤) ∨ ∀ x : G, x ^ 2 = 1 := by
  by_cases h4 : ∃ x : G, orderOf x = 4
  · obtain ⟨x, hx⟩ := h4
    exact Or.inl ⟨x, hx, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hx, hcard])⟩
  · refine Or.inr fun x ↦ orderOf_dvd_iff_pow_eq_one.mp ?_
    push Not at h4; have hdvd : orderOf x ∣ 4 := hcard ▸ orderOf_dvd_natCard x
    have hpos := orderOf_pos x; have hne4 := h4 x; have hle := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf x <;> omega

/-- Every group of cardinality `4` is commutative. -/
theorem isMulCommutative_of_natCard_eq_four {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 4) : IsMulCommutative G := by
  rcases order_four_dichotomy hcard with ⟨x, _, htop⟩ | hsq
  · have : IsCyclic G := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, htop⟩; infer_instance
  · exact isMulCommutative_of_forall_sq_eq_one hsq

/-- Every finite non-abelian group of order `2 * p` (`p` odd prime) is `DihedralGroup p`. -/
theorem nonempty_mulEquiv_dihedralGroup_of_natCard_eq_two_mul_prime {G : Type*} [Group G]
    [Finite G] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hcard : Nat.card G = 2 * p)
    (hnc : ¬ IsMulCommutative G) : Nonempty (G ≃* DihedralGroup p) := by
  have : Fact p.Prime := ⟨hp⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp_gt2 : 2 < p := by have := hp.two_le; omega
  obtain ⟨r, hr⟩ :=
    exists_prime_orderOf_dvd_card' (G := G) p (by rw [hcard]; exact dvd_mul_left p 2)
  obtain ⟨s, hs⟩ :=
    exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hcard]; exact dvd_mul_right 2 p)
  have hs_sq : s * s = 1 := by rw [← sq, ← hs, pow_orderOf_eq_one]
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs
  let N := Subgroup.zpowers r
  have hN_norm : N.Normal := Subgroup.normal_of_index_eq_two <| by
    have h := N.index_mul_card; rw [Nat.card_zpowers, hr, hcard] at h
    exact Nat.eq_of_mul_eq_mul_right hp.pos h
  have hcop : Nat.Coprime (Nat.card (Subgroup.zpowers s)) p := by
    rw [Nat.card_zpowers, hs]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr fun hd ↦ hp2 ((hp.dvd_iff_eq (by decide)).mp hd)
  obtain ⟨h, hh_ne1⟩ := exists_conjZPowersHom_ne_one_of_not_comm (by omega : 1 < p) hr hN_norm
    (Subgroup.zpowers s) hcop (by rw [Nat.card_zpowers, hs, hcard]) hnc
  let φ := conjZPowersHom (by omega : 1 < p) hr hN_norm
  have hφs_ne1 : φ s ≠ 1 := fun h1 ↦ by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
    exact hh_ne1 (by rw [← hk, map_zpow, h1, one_zpow])
  have hφ_sq : (φ s : ZMod p) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, show φ s ^ 2 = 1 by rw [← map_pow, sq, hs_sq, map_one],
      Units.val_one]
  rcases sq_eq_one_iff.mp hφ_sq with h1 | hneg
  · exact absurd (Units.ext h1) hφs_ne1
  · exact ⟨dihedralMulEquivOfInvConj hp_gt2 hr hs_sq hs1
      ((conjZPowersHom_eq_neg_one_iff hp_gt2 hr hN_norm).mp (Units.ext hneg)) hcard⟩

/-- Every finite non-abelian group of order `6` is isomorphic to `DihedralGroup 3`. -/
theorem nonempty_mulEquiv_of_natCard_eq_six {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 6) (hnc : ¬ IsMulCommutative G) : Nonempty (G ≃* DihedralGroup 3) :=
  nonempty_mulEquiv_dihedralGroup_of_natCard_eq_two_mul_prime (by decide) (by decide) hcard hnc

/-- Every finite non-abelian group of order `10` is isomorphic to `DihedralGroup 5`. -/
theorem nonempty_mulEquiv_of_natCard_eq_ten {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 10) (hnc : ¬ IsMulCommutative G) : Nonempty (G ≃* DihedralGroup 5) :=
  nonempty_mulEquiv_dihedralGroup_of_natCard_eq_two_mul_prime (by decide) (by decide) hcard hnc

/-- Every finite non-abelian group of order `8` is isomorphic to `DihedralGroup 4` or
`QuaternionGroup 2`. -/
theorem nonempty_mulEquiv_of_natCard_eq_eight {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 8) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have hnot_cyc : ¬ IsCyclic G := fun _ ↦ hnc inferInstance
  obtain ⟨a, ha4⟩ : ∃ a : G, orderOf a = 4 := by
    by_contra hall; push Not at hall
    refine hnc (isMulCommutative_of_forall_sq_eq_one fun g ↦ orderOf_dvd_iff_pow_eq_one.mp ?_)
    have hdvd : orderOf g ∣ 8 := hcard ▸ orderOf_dvd_natCard g
    have hpos := orderOf_pos g; have hne4 := hall g; have hle := Nat.le_of_dvd (by decide) hdvd
    have hne8 : orderOf g ≠ 8 := fun h8 ↦ hnot_cyc (isCyclic_iff_exists_zpowers_eq_top.mpr
      ⟨g, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, h8, hcard])⟩)
    interval_cases orderOf g <;> omega
  have hA_idx : (Subgroup.zpowers a).index = 2 := by
    have h := (Subgroup.zpowers a).index_mul_card; rw [Nat.card_zpowers, ha4, hcard] at h; omega
  rcases IsPGroup.nonempty_mulEquiv_of_card_two_pow_of_index_eq_two (n := 3)
      (by simpa using hcard) hnot_cyc hA_idx with
    hprod | ⟨h4, _⟩ | ⟨_, hD⟩ | ⟨_, hQ⟩ | ⟨h4, _⟩
  · obtain ⟨e⟩ := hprod; exact absurd (isMulCommutative_of_mulEquiv e) hnc
  · omega
  · exact Or.inl hD
  · exact Or.inr hQ
  · omega

/-- Every finite non-abelian group of order `12` is isomorphic to `DihedralGroup 6`,
`QuaternionGroup 3`, or `alternatingGroup (Fin 4)`. -/
theorem nonempty_mulEquiv_of_natCard_eq_twelve {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 12) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 6) ∨ Nonempty (G ≃* QuaternionGroup 3) ∨
      Nonempty (G ≃* alternatingGroup (Fin 4)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₃ : Sylow 3 G := Classical.arbitrary _
  obtain ⟨hP₃_card, _, hn3_dvd, hn3_mod, hn3_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 4) P₃ (by simpa using hcard) (by decide)
  have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 4 := by
    have := Nat.le_of_dvd (by decide) hn3_dvd; interval_cases Nat.card (Sylow 3 G) <;> omega
  rcases hn3_cases with hn3_one | hn3_four
  · obtain ⟨c, hc, _, hc_norm⟩ :=
      exists_normal_zpowers_of_sylow_unique P₃ (by simpa using hP₃_card) hn3_one
    let P₂ : Sylow 2 G := Classical.arbitrary _
    have hP₂_four : Nat.card P₂ = 4 :=
      (sylow_card_and_index (k := 2) (m := 3) P₂ hcard (by decide)).1
    rcases order_four_dichotomy hP₂_four with ⟨x, hx_ord, hx_top⟩ | hP₂_exp
    · have : IsCyclic P₂ := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, hx_top⟩
      obtain ⟨y, hy_ne1⟩ := exists_conjZPowersHom_ne_one_of_not_comm (by decide : 1 < 3) hc hc_norm
        P₂.1 (by rw [hP₂_four]; decide) (by rw [hP₂_four, hcard]) hnc
      let φ := conjZPowersHom (by decide : 1 < 3) hc hc_norm
      have hφx_ne1 : φ x.1 ≠ 1 := fun h1 ↦ by
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hx_top ▸ Subgroup.mem_top y)
        exact hy_ne1 (by rw [← congrArg Subtype.val hk, Subgroup.coe_zpow, map_zpow, h1, one_zpow])
      rcases zmod3_units_eq (φ x.1) with h1 | hneg
      · exact absurd h1 hφx_ne1
      · exact Or.inr (Or.inl ⟨quaternion_of_order_four_inv_action (by decide) (by decide) hc
          ((Subgroup.orderOf_coe x).trans hx_ord)
          ((conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) hc hc_norm).mp hneg) hcard⟩)
    · obtain ⟨e⟩ := dihedral_of_kleinFour_action (p := 3) (by decide) (by decide) hc hc_norm
        P₂.1 hP₂_four hP₂_exp hcard hnc (fun u _ ↦ zmod3_units_eq u)
      exact Or.inl ⟨e⟩
  · let α := MulAction.toPermHom G (Sylow 3 G)
    have hQ3_all : ∀ Q : Sylow 3 G, Nat.card Q = 3 := fun Q ↦
      by simpa using (sylow_card_and_index (k := 1) (m := 4) Q (by simpa using hcard) (by decide)).1
    have hnorm_eq : ∀ Q : Sylow 3 G, Subgroup.normalizer (Q : Set G) = Q.1 := fun Q ↦ by
      have hmul := (Subgroup.normalizer (Q : Set G)).index_mul_card
      rw [← Q.card_eq_index_normalizer, hn3_four, hcard] at hmul
      have hncard : Nat.card ↥(Subgroup.normalizer (Q : Set G)) = 3 := by omega
      exact (Subgroup.eq_of_le_of_card_ge Subgroup.le_normalizer
        (hncard.trans (hQ3_all Q).symm).le).symm
    have hα_inj : Function.Injective α := (MonoidHom.ker_eq_bot_iff α).mp <|
      (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦ by
        have : Nontrivial (Sylow 3 G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨Q₁, Q₂, hne⟩ := exists_pair_ne (Sylow 3 G)
        have hfix : ∀ Q : Sylow 3 G, g ∈ Q.1 := fun Q ↦ by
          rw [← hnorm_eq Q]; exact Sylow.smul_eq_iff_mem_normalizer.mp
            (Equiv.Perm.ext_iff.mp (MonoidHom.mem_ker.mp hg) Q)
        have hm : g ∈ Q₁.1 ⊓ Q₂.1 := ⟨hfix Q₁, hfix Q₂⟩
        rwa [prime_sylow_inf_eq_bot (hQ3_all Q₁) (hQ3_all Q₂) hne, Subgroup.mem_bot] at hm
    let ePerm := (Finite.equivFinOfCardEq hn3_four).permCongrHom
    let ψ : G →* Equiv.Perm (Fin 4) := ePerm.toMonoidHom.comp α
    have hψ_inj : Function.Injective ψ := ePerm.injective.comp hα_inj
    have hrange_card : Nat.card ψ.range = 12 := (Nat.card_range_of_injective hψ_inj).trans hcard
    have hrange_idx : ψ.range.index = 2 := by
      have hmul := ψ.range.index_mul_card
      rw [hrange_card, Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin,
        show Nat.factorial 4 = 24 by decide] at hmul; omega
    have halt_card : Nat.card (alternatingGroup (Fin 4)) = 12 := by
      rw [nat_card_alternatingGroup, Nat.card_eq_fintype_card, Fintype.card_fin]; decide
    have halt_eq : alternatingGroup (Fin 4) = ψ.range :=
      Subgroup.eq_of_le_of_card_ge (Equiv.Perm.alternatingGroup_le_of_index_le_two (by omega))
        (by rw [hrange_card, halt_card])
    let eG : G ≃* ψ.range := MulEquiv.ofBijective ψ.rangeRestrict
      ⟨fun a b h ↦ hψ_inj (congrArg Subtype.val h), ψ.rangeRestrict_surjective⟩
    exact Or.inr (Or.inr ⟨eG.trans (MulEquiv.subgroupCongr halt_eq.symm)⟩)

/-- Every finite non-abelian group of order `20` is isomorphic to `DihedralGroup 10`,
`QuaternionGroup 5`, or `Frobenius20`. -/
theorem nonempty_mulEquiv_of_natCard_eq_twenty {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 20) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 10) ∨ Nonempty (G ≃* QuaternionGroup 5) ∨
      Nonempty (G ≃* Frobenius20) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₅ : Sylow 5 G := Classical.arbitrary (Sylow 5 G)
  obtain ⟨hP₅_card, _, hn5_dvd, hn5_mod, hn5_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 4) P₅ (by simpa using hcard) (by decide)
  have hn5_one : Nat.card (Sylow 5 G) = 1 := by
    have hle := Nat.le_of_dvd (by decide) hn5_dvd; interval_cases Nat.card (Sylow 5 G) <;> omega
  obtain ⟨a, ha, _, ha_norm⟩ :=
    exists_normal_zpowers_of_sylow_unique P₅ (by simpa using hP₅_card) hn5_one
  let P₂ : Sylow 2 G := Classical.arbitrary (Sylow 2 G)
  have hP₂_four : Nat.card P₂ = 4 :=
    by simpa using (sylow_card_and_index (k := 2) (m := 5) P₂ (by simpa using hcard) (by decide)).1
  rcases order_four_dichotomy hP₂_four with ⟨b, hb_ord, hb_top⟩ | hP₂_exp
  · have : IsCyclic P₂ := isCyclic_iff_exists_zpowers_eq_top.mpr ⟨b, hb_top⟩
    obtain ⟨y, hy_ne1⟩ := exists_conjZPowersHom_ne_one_of_not_comm (by decide : 1 < 5) ha ha_norm
      P₂.1 (by rw [hP₂_four]; decide) (by rw [hP₂_four, hcard]) hnc
    let φ := conjZPowersHom (by decide : 1 < 5) ha ha_norm
    have hφb_ne1 : φ b.1 ≠ 1 := fun h1 ↦ by
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hb_top ▸ Subgroup.mem_top y)
      exact hy_ne1 (by rw [← congrArg Subtype.val hk, Subgroup.coe_zpow, map_zpow, h1, one_zpow])
    have hb1_ord : orderOf b.1 = 4 := (Subgroup.orderOf_coe b).trans hb_ord
    have hdisj_P : P₂.1 ⊓ Subgroup.zpowers a = ⊥ :=
      inf_eq_bot_of_coprime _ _ (by rw [hP₂_four, Nat.card_zpowers, ha]; decide)
    have hfrob_of : ∀ x : P₂, orderOf x.1 = 4 → φ x.1 = frobenius20Unit →
        Nonempty (G ≃* Frobenius20) := fun x hx_o hφx ↦ by
      have hconj : x.1 * a * x.1⁻¹ = a ^ (frobenius20Unit : ZMod 5).val := by
        simpa [φ, hφx] using conjZPowersHom_spec (by decide : 1 < 5) ha ha_norm x.1
      have hdisj : ∀ j : Fin 4, x.1 ^ (j : ℕ) ∈ Subgroup.zpowers a → (j : ℕ) = 0 := fun j hj ↦ by
        have hm : x.1 ^ (j : ℕ) ∈ P₂.1 ⊓ Subgroup.zpowers a := ⟨P₂.1.pow_mem x.2 _, hj⟩
        rw [hdisj_P, Subgroup.mem_bot] at hm
        exact Nat.eq_zero_of_dvd_of_lt ((dvd_of_eq hx_o.symm).trans (orderOf_dvd_of_pow_eq_one hm))
          j.isLt
      exact ⟨(splitMetacyclicMulEquiv 5 4 frobenius20Unit frobenius20Unit_pow_four ha
        (by rw [← hx_o, pow_orderOf_eq_one]) hconj hdisj hcard).symm⟩
    rcases zmod5_units_eq (φ b.1) with h1 | hneg | hfrob | hfrob_inv
    · exact absurd h1 hφb_ne1
    · exact Or.inr (Or.inl ⟨quaternion_of_order_four_inv_action (by decide) (by decide) ha hb1_ord
        ((conjZPowersHom_eq_neg_one_iff (by decide : 2 < 5) ha ha_norm).mp hneg) hcard⟩)
    · exact Or.inr (Or.inr (hfrob_of b hb1_ord hfrob))
    · exact Or.inr (Or.inr (hfrob_of b⁻¹ (by rw [Subgroup.coe_inv, orderOf_inv, hb1_ord])
        (by rw [Subgroup.coe_inv, map_inv, hfrob_inv, inv_inv])))
  · obtain ⟨e⟩ := dihedral_of_kleinFour_action (p := 5) (by decide) (by decide) ha ha_norm
      P₂.1 hP₂_four hP₂_exp hcard hnc zmod5_units_sq_eq_one
    exact Or.inl ⟨e⟩

private theorem isCyclic_of_natCard_eq_fifteen {H : Type*} [Group H] [Finite H]
    (hH : Nat.card H = 15) : IsCyclic H := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let Q₅ : Sylow 5 H := Classical.arbitrary _; let Q₃ : Sylow 3 H := Classical.arbitrary _
  obtain ⟨hQ₅_card, _, hn5_dvd, hn5_mod, hn5_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 3) Q₅ (by simpa using hH) (by decide)
  obtain ⟨hQ₃_card, _, hn3_dvd, hn3_mod, hn3_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 5) Q₃ (by simpa using hH) (by decide)
  have hn5 : Nat.card (Sylow 5 H) = 1 := by
    have := Nat.le_of_dvd (by decide) hn5_dvd; interval_cases Nat.card (Sylow 5 H) <;> omega
  have hn3 : Nat.card (Sylow 3 H) = 1 := by
    have := Nat.le_of_dvd (by decide) hn3_dvd; interval_cases Nat.card (Sylow 3 H) <;> omega
  obtain ⟨x, hx, _, hx_n⟩ := exists_normal_zpowers_of_sylow_unique Q₃ (by simpa using hQ₃_card) hn3
  obtain ⟨y, hy, _, hy_n⟩ := exists_normal_zpowers_of_sylow_unique Q₅ (by simpa using hQ₅_card) hn5
  have hdisj : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ :=
    inf_eq_bot_of_coprime _ _ (by rw [Nat.card_zpowers, hx, Nat.card_zpowers, hy]; decide)
  have hcomm : Commute x y := show x * y = y * x by
    have hmem3 : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers x := by
      rw [show x * y * x⁻¹ * y⁻¹ = x * (y * x⁻¹ * y⁻¹) by group]
      exact (Subgroup.zpowers x).mul_mem (Subgroup.mem_zpowers x)
        (hx_n.conj_mem _ ((Subgroup.zpowers x).inv_mem (Subgroup.mem_zpowers x)) y)
    have hmem5 : x * y * x⁻¹ * y⁻¹ ∈ Subgroup.zpowers y :=
      (Subgroup.zpowers y).mul_mem (hy_n.conj_mem _ (Subgroup.mem_zpowers y) x)
        ((Subgroup.zpowers y).inv_mem (Subgroup.mem_zpowers y))
    have h1 : x * y * x⁻¹ * y⁻¹ = 1 := Subgroup.mem_bot.mp (hdisj ▸ ⟨hmem3, hmem5⟩)
    calc x * y = (x * y * x⁻¹ * y⁻¹) * (y * x) := by group
      _ = y * x := by rw [h1, one_mul]
  have hxy_ord : orderOf (x * y) = 15 := by
    rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hx, hy]; decide), hx, hy]
  exact isCyclic_iff_exists_zpowers_eq_top.mpr
    ⟨x * y, Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hxy_ord, hH])⟩

private theorem le_card_orderOf_eq_prime_of_sylow {G : Type*} [Group G] [Finite G] {p : ℕ}
    [hp : Fact p.Prime] (hSylow : ∀ Q : Sylow p G, Nat.card Q = p) :
    Nat.card (Sylow p G) * (p - 1) ≤ Nat.card {g : G // orderOf g = p} := by
  classical
  have : Fintype G := Fintype.ofFinite G; have : Fintype (Sylow p G) := Fintype.ofFinite _
  let f : (Σ Q : Sylow p G, {x : Q.1 // x ≠ 1}) → {g : G // orderOf g = p} := fun ⟨Q, x, hx1⟩ ↦
    ⟨x.1, (hp.out.eq_one_or_self_of_dvd _ ((dvd_of_eq (Subgroup.orderOf_coe x)).trans
      ((orderOf_dvd_natCard x).trans (dvd_of_eq (hSylow Q))))).resolve_left fun h1 ↦
        hx1 (Subtype.ext (orderOf_eq_one_iff.mp h1))⟩
  have hinj : Function.Injective f := fun ⟨Q₁, x₁, hx₁⟩ ⟨Q₂, x₂, hx₂⟩ heq ↦ by
    have hx_eq : x₁.1 = x₂.1 := congrArg Subtype.val heq
    have hQ_eq : Q₁ = Q₂ := by
      by_contra hne; have hm : x₁.1 ∈ Q₁.1 ⊓ Q₂.1 := ⟨x₁.2, hx_eq ▸ x₂.2⟩
      rw [prime_sylow_inf_eq_bot (hSylow Q₁) (hSylow Q₂) hne, Subgroup.mem_bot] at hm
      exact hx₁ (Subtype.ext hm)
    subst hQ_eq; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext hx_eq)))
  have hfib : ∀ Q : Sylow p G, Fintype.card {x : Q.1 // x ≠ 1} = p - 1 := fun Q ↦ by
    have hQc : Nat.card Q.1 = p := hSylow Q
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, ← Nat.card_eq_fintype_card, hQc]
  have hdom : Nat.card (Σ Q : Sylow p G, {x : Q.1 // x ≠ 1}) = Nat.card (Sylow p G) * (p - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  exact hdom ▸ Nat.card_le_card_of_injective f hinj

/-- Every finite non-abelian group of order `30` is isomorphic to `DihedralGroup 15`,
`MetacyclicU30`, or `DihedralGroup 5 × Multiplicative (ZMod 3)`. -/
theorem nonempty_mulEquiv_of_natCard_eq_thirty {G : Type*} [Group G] [Finite G]
    (hcard : Nat.card G = 30) (hnc : ¬ IsMulCommutative G) :
    Nonempty (G ≃* DihedralGroup 15) ∨ Nonempty (G ≃* MetacyclicU30) ∨
      Nonempty (G ≃* DihedralGroup 5 × Multiplicative (ZMod 3)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P₅ : Sylow 5 G := Classical.arbitrary _; let P₃ : Sylow 3 G := Classical.arbitrary _
  obtain ⟨hP₅_card, _, hn5_dvd, hn5_mod, hn5_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 6) P₅ (by simpa using hcard) (by decide)
  obtain ⟨hP₃_card, _, hn3_dvd, hn3_mod, hn3_pos⟩ :=
    sylow_card_and_index (k := 1) (m := 10) P₃ (by simpa using hcard) (by decide)
  have hP₅_five : Nat.card ↥P₅.1 = 5 := by simpa using hP₅_card
  have hP₃_three : Nat.card ↥P₃.1 = 3 := by simpa using hP₃_card
  have hex_N : ∃ N : Subgroup G, Nat.card N = 15 := by
    have hn5_cases : Nat.card (Sylow 5 G) = 1 ∨ Nat.card (Sylow 5 G) = 6 := by
      have := Nat.le_of_dvd (by decide) hn5_dvd; interval_cases Nat.card (Sylow 5 G) <;> omega
    have hn3_cases : Nat.card (Sylow 3 G) = 1 ∨ Nat.card (Sylow 3 G) = 10 := by
      have := Nat.le_of_dvd (by decide) hn3_dvd; interval_cases Nat.card (Sylow 3 G) <;> omega
    rcases hn5_cases with hn5_one | hn5_six
    · have : Subsingleton (Sylow 5 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
      have hle : P₃.1 ≤ Subgroup.normalizer (P₅.1 : Set G) := by
        rw [Subgroup.normalizer_eq_top_iff.mpr P₅.normal_of_subsingleton]; exact le_top
      exact ⟨P₅.1 ⊔ P₃.1, by rw [(mem_sup_and_natCard_of_le_normalizer _ _ hle).2
        (inf_eq_bot_of_coprime _ _ (by rw [hP₅_five, hP₃_three]; decide)), hP₅_five, hP₃_three]⟩
    · rcases hn3_cases with hn3_one | hn3_ten
      · have : Subsingleton (Sylow 3 G) := Finite.card_le_one_iff_subsingleton.mp (by omega)
        have hle : P₅.1 ≤ Subgroup.normalizer (P₃.1 : Set G) := by
          rw [Subgroup.normalizer_eq_top_iff.mpr P₃.normal_of_subsingleton]; exact le_top
        exact ⟨P₃.1 ⊔ P₅.1, by rw [(mem_sup_and_natCard_of_le_normalizer _ _ hle).2
          (inf_eq_bot_of_coprime _ _ (by rw [hP₃_three, hP₅_five]; decide)), hP₃_three, hP₅_five]⟩
      · exfalso; classical
        have : Fintype G := Fintype.ofFinite G
        have hle5 := le_card_orderOf_eq_prime_of_sylow fun Q : Sylow 5 G ↦
          (sylow_card_and_index (k := 1) (m := 6) Q hcard (by decide)).1
        have hle3 := le_card_orderOf_eq_prime_of_sylow fun Q : Sylow 3 G ↦
          (sylow_card_and_index (k := 1) (m := 10) Q hcard (by decide)).1
        rw [hn5_six] at hle5; rw [hn3_ten] at hle3
        let S₅ := Finset.univ.filter fun g : G ↦ orderOf g = 5
        let S₃ := Finset.univ.filter fun g : G ↦ orderOf g = 3
        have hS₅ : Nat.card {g : G // orderOf g = 5} = S₅.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S₅ (by simp [S₅])]
        have hS₃ : Nat.card {g : G // orderOf g = 3} = S₃.card := by
          rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype S₃ (by simp [S₃])]
        have hsum : S₅.card + S₃.card ≤ Nat.card G := by
          rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ _ _ ↦ by omega),
            Nat.card_eq_fintype_card]; exact Finset.card_le_univ _
        omega
  obtain ⟨N, hN_card⟩ := hex_N
  have hN_norm : N.Normal := Subgroup.normal_of_index_eq_two
    (by have hmul := N.index_mul_card; rw [hN_card, hcard] at hmul; omega)
  obtain ⟨c₀, hc₀_top⟩ :=
    isCyclic_iff_exists_zpowers_eq_top.mp (isCyclic_of_natCard_eq_fifteen hN_card)
  let c : G := c₀.1
  have hc_ord : orderOf c = 15 := (Subgroup.orderOf_coe c₀).trans
    (by rw [← Nat.card_zpowers, hc₀_top, Subgroup.card_top, hN_card])
  have hc_norm : (Subgroup.zpowers c).Normal :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr c₀.2)
      (by rw [Nat.card_zpowers, hc_ord, hN_card])).symm ▸ hN_norm
  let a₃ : G := c ^ 5; let a₅ : G := c ^ 3
  have ha₃_ord : orderOf a₃ = 3 := by rw [orderOf_pow' c (by decide : 5 ≠ 0), hc_ord]; decide
  have ha₅_ord : orderOf a₅ = 5 := by rw [orderOf_pow' c (by decide : 3 ≠ 0), hc_ord]; decide
  have hpow_norm : ∀ r : ℕ, (Subgroup.zpowers (c ^ r)).Normal := fun r ↦ ⟨fun x hx g ↦ by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hc_norm.conj_mem c (Subgroup.mem_zpowers c) g)
    have hcr : (g * c * g⁻¹) ^ r = g * c ^ r * g⁻¹ := (map_pow (MulAut.conj g) c r).symm
    refine ⟨k * m, show (c ^ r) ^ (k * m) = g * (c ^ r) ^ k * g⁻¹ from ?_⟩
    calc (c ^ r) ^ (k * m) = ((c ^ m) ^ r) ^ k := by
          simp only [← zpow_natCast, ← zpow_mul]; congr 1; ring
      _ = (g * c ^ r * g⁻¹) ^ k := by rw [hm, hcr]
      _ = g * (c ^ r) ^ k * g⁻¹ := (map_zpow (MulAut.conj g) (c ^ r) k).symm⟩
  have ha₃_norm : (Subgroup.zpowers a₃).Normal := hpow_norm 5
  have ha₅_norm : (Subgroup.zpowers a₅).Normal := hpow_norm 3
  have hc_decomp : a₃ ^ 2 * a₅ ^ 2 = c := by
    calc a₃ ^ 2 * a₅ ^ 2 = c ^ 15 * c := by
          simp only [a₃, a₅, ← pow_mul, ← pow_add]; rw [show 10 + 6 = 15 + 1 by rfl, pow_succ]
      _ = c := by rw [← hc_ord, pow_orderOf_eq_one, one_mul]
  have ha_comm : Commute a₅ a₃ := (Commute.refl c).pow_pow 3 5
  obtain ⟨s, hs_ord⟩ := exists_prime_orderOf_dvd_card' (G := G) 2 (by rw [hcard]; decide)
  have hs_sq : s * s = 1 := by rw [← sq, ← hs_ord, pow_orderOf_eq_one]
  have hs1 : s ≠ 1 := by rintro rfl; simp at hs_ord
  have h3_cases : s * a₃ * s⁻¹ = a₃ ∨ s * a₃ * s⁻¹ = a₃⁻¹ :=
    (zmod3_units_eq (conjZPowersHom (by decide : 1 < 3) ha₃_ord ha₃_norm s)).imp
      (conjZPowersHom_eq_one_iff (by decide) ha₃_ord ha₃_norm).mp
      (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 3) ha₃_ord ha₃_norm).mp
  have h5_cases : s * a₅ * s⁻¹ = a₅ ∨ s * a₅ * s⁻¹ = a₅⁻¹ :=
    (zmod5_units_sq_eq_one (conjZPowersHom (by decide : 1 < 5) ha₅_ord ha₅_norm s)
      (by rw [← map_pow, sq, hs_sq, map_one])).imp
      (conjZPowersHom_eq_one_iff (by decide) ha₅_ord ha₅_norm).mp
      (conjZPowersHom_eq_neg_one_iff (by decide : 2 < 5) ha₅_ord ha₅_norm).mp
  rcases h3_cases with hs3 | hs3 <;> rcases h5_cases with hs5 | hs5
  · exfalso
    have hsc : s * c * s⁻¹ = c := by
      calc s * c * s⁻¹ = (s * a₃ * s⁻¹) ^ 2 * (s * a₅ * s⁻¹) ^ 2 := by
            rw [← hc_decomp]; simp only [sq]; group
        _ = c := by rw [hs3, hs5, hc_decomp]
    obtain ⟨h, hh_ne1⟩ := exists_conjZPowersHom_ne_one_of_not_comm (by decide : 1 < 15) hc_ord
      hc_norm (Subgroup.zpowers s) (by rw [Nat.card_zpowers, hs_ord]; decide)
      (by rw [Nat.card_zpowers, hs_ord, hcard]) hnc
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp h.2
    have hφc_s := (conjZPowersHom_eq_one_iff (by decide : 1 < 15) hc_ord hc_norm).mpr hsc
    exact hh_ne1 (by rw [← hk, map_zpow, hφc_s, one_zpow])
  · let H := Subgroup.zpowers a₅ ⊔ Subgroup.zpowers s; let K := Subgroup.zpowers a₃
    have hle_norm : Subgroup.zpowers s ≤ Subgroup.normalizer (Subgroup.zpowers a₅ : Set G) := by
      rw [Subgroup.normalizer_eq_top_iff.mpr ha₅_norm]; exact le_top
    have hH_card : Nat.card H = 10 := by
      rw [(mem_sup_and_natCard_of_le_normalizer _ _ hle_norm).2 (inf_eq_bot_of_coprime _ _
        (by rw [Nat.card_zpowers, ha₅_ord, Nat.card_zpowers, hs_ord]; decide)),
        Nat.card_zpowers, ha₅_ord, Nat.card_zpowers, hs_ord]
    have hK_card : Nat.card K = 3 := by rw [Nat.card_zpowers, ha₃_ord]
    have hcomm_s3 : Commute a₃ s := show a₃ * s = s * a₃ by
      calc a₃ * s = (s * a₃ * s⁻¹) * s := by rw [hs3]
        _ = s * a₃ := by group
    have hHK_le : H ≤ Subgroup.centralizer (K : Set G) := sup_le
      (Subgroup.zpowers_le.mpr fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk; exact (ha_comm.symm.zpow_left m).eq)
      (Subgroup.zpowers_le.mpr fun k hk ↦ by
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk; exact (hcomm_s3.zpow_left m).eq)
    let eG := mulEquivProdOfCentralizing H K (fun h hh k hk ↦ (hHK_le hh k hk).symm)
      (inf_eq_bot_of_coprime H K (by rw [hH_card, hK_card]; decide))
      (by rw [hH_card, hK_card, hcard])
    let a₅' : H := ⟨a₅, (le_sup_left : Subgroup.zpowers a₅ ≤ H) (Subgroup.mem_zpowers a₅)⟩
    let s' : H := ⟨s, (le_sup_right : Subgroup.zpowers s ≤ H) (Subgroup.mem_zpowers s)⟩
    let eH : H ≃* DihedralGroup 5 := dihedralMulEquivOfInvConj (r := a₅') (s := s')
      (by decide : 2 < 5) ((Subgroup.orderOf_coe a₅').symm.trans ha₅_ord) (Subtype.ext hs_sq)
      (fun h1 ↦ hs1 (congrArg Subtype.val h1)) (Subtype.ext hs5) hH_card
    let a₃' : K := ⟨a₃, Subgroup.mem_zpowers a₃⟩
    let eK : K ≃* Multiplicative (ZMod 3) := (zmodMulEquivOfGenerator (g := a₃') (fun ⟨x, hx⟩ ↦ by
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx; exact ⟨m, Subtype.ext rfl⟩) hK_card).symm
    exact Or.inr (Or.inr ⟨eG.trans (MulEquiv.prodCongr eH eK)⟩)
  · have hcomm_5s : Commute a₅ s := show a₅ * s = s * a₅ by
      calc a₅ * s = (s * a₅ * s⁻¹) * s := by rw [hs5]
        _ = s * a₅ := by group
    have hu_ord : orderOf (a₅ * s) = 10 := by
      rw [hcomm_5s.orderOf_mul_eq_mul_orderOf_of_coprime (by rw [ha₅_ord, hs_ord]; decide),
        ha₅_ord, hs_ord]
    have hc3_pow : a₃ ^ 3 = 1 := by rw [← ha₃_ord, pow_orderOf_eq_one]
    have ha₃_sq : a₃ ^ 2 = a₃⁻¹ := (inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hc3_pow])).symm
    have hconj_u : (a₅ * s) * a₃ * (a₅ * s)⁻¹ = a₃ ^ ((-1 : (ZMod 3)ˣ) : ZMod 3).val := by
      rw [Units.val_neg, Units.val_one, ZMod.val_neg_one 2, ha₃_sq]
      calc (a₅ * s) * a₃ * (a₅ * s)⁻¹ = a₅ * (s * a₃ * s⁻¹) * a₅⁻¹ := by group
        _ = a₃⁻¹ := by rw [hs3, ha_comm.inv_right.eq, mul_inv_cancel_right]
    have hdisj_u : ∀ j : Fin 10, (a₅ * s) ^ (j : ℕ) ∈ Subgroup.zpowers a₃ → (j : ℕ) = 0 := by
      intro j hj; obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hj
      have hpow3 : ((a₅ * s) ^ (j : ℕ)) ^ 3 = 1 := by
        calc ((a₅ * s) ^ (j : ℕ)) ^ 3 = (a₃ ^ 3) ^ k := by
              rw [← hk]; simp only [← zpow_natCast, ← zpow_mul]; congr 1; ring
          _ = 1 := by rw [hc3_pow, one_zpow]
      rw [← pow_mul] at hpow3
      exact Nat.eq_zero_of_dvd_of_lt ((by decide : Nat.Coprime 10 3).dvd_of_dvd_mul_right
        ((dvd_of_eq hu_ord.symm).trans (orderOf_dvd_of_pow_eq_one hpow3))) j.isLt
    exact Or.inr (Or.inl ⟨(splitMetacyclicMulEquiv 3 10 (-1) zmod3_neg_one_pow_ten ha₃_ord
      (by rw [← hu_ord, pow_orderOf_eq_one]) hconj_u hdisj_u hcard).symm⟩)
  · have hsc : s * c * s⁻¹ = c⁻¹ := by
      calc s * c * s⁻¹ = (s * a₃ * s⁻¹) ^ 2 * (s * a₅ * s⁻¹) ^ 2 := by
            rw [← hc_decomp]; simp only [sq]; group
        _ = c⁻¹ := by
          rw [hs3, hs5, inv_pow, inv_pow, ← mul_inv_rev, ← (ha_comm.symm.pow_pow 2 2).eq, hc_decomp]
    exact Or.inl ⟨dihedralMulEquivOfInvConj (by decide : 2 < 15) hc_ord hs_sq hs1 hsc hcard⟩

end Papers.arxiv_2310_19370
