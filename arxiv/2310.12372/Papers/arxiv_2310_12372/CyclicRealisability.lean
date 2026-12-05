module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgiana Fasolă, Marius Tărnăuceanu, "On
   groups occurring as absolute centers of finite groups", arXiv:2310.12372,
   https://arxiv.org/abs/2310.12372. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12372.Automorphism
public import Papers.arxiv_2310_12372.PrimePowerOrder
public import Papers.arxiv_2310_12372.Realisability

/-!
# Complete L-Realisability of Finite Cyclic Groups

This module completes the proof of the main theorem of Georgiana Fasolă and Marius Tărnăuceanu,
*On groups occurring as absolute centers of finite groups* (`arXiv:2310.12372v1`): every finite
cyclic group is finitely completely $L$-realisable, where $L(H)$ denotes Hegarty's absolute center
of a group $H$.

1. **Prime-power absolute centers and characteristic intermediate subgroups**: for primes $p, q$,
   $\alpha > 0$, and $o_p(r) = q^\alpha$, we prove $L(\mathrm{ZM}(p, q^{2\alpha}, r)) =
   Z(\mathrm{ZM}(p, q^{2\alpha}, r)) \simeq C_{q^\alpha}$, establish the existential prime-power
   realization, compute $L(S_\beta) \simeq C_{q^\beta}$ on the characteristic intermediate
   subgroups $S_\beta = \langle a, b^{q^{\alpha - \beta}} \rangle$ ($1 \le \beta \le \alpha$),
   prove the positive-$\beta$ sharpness witness that $\mathrm{ZM}(5, 16, 2)$ has no subgroup
   isomorphic to $\mathrm{ZM}(5, 8, 2)$, and package the uniform $0 \le \beta \le \alpha$ family
   `ZMGroup.characteristicPrimePowSubgroup`.
2. **Complete $L$-realisability of finite cyclic groups**: decomposing $C_N$ ($N \ge 1$) across its
   prime-power primary components via the Chinese Remainder Theorem and assembling pairwise-coprime
   ZM-group factors $\prod_i \mathrm{ZM}(p_i, q_i^{2\alpha_i}, r_i)$, we prove finite complete
   $L$-realisability of `Multiplicative (ZMod N)` for every $N \in \mathbb{N}^*$ and transport it
   across `zmodCyclicMulEquiv` to every finite cyclic group `G : Type u` in an arbitrary universe,
   together with a composite sanity check on $C_{12}$.

## Main declarations

- **Prime-power absolute centers**: `ZMGroup.sqModStep_prime_pow_two_mul`,
  `ZMGroup.absoluteCenter_prime_pow_two_mul_eq_center`,
  `ZMGroup.natCard_absoluteCenter_prime_pow_two_mul`,
  `ZMGroup.nonempty_absoluteCenter_prime_pow_two_mul_mulEquiv`,
  `ZMGroup.exists_zmTriple_prime_pow_absoluteCenter_mulEquiv`.
- **Characteristic intermediate subgroups and $\mathrm{ZM}(5, 16, 2)$ witness**:
  `ZMGroup.sqModStep_pow_prime_pow_sub`, `ZMGroup.natCard_absoluteCenter_primePowSubgroup`,
  `ZMGroup.nonempty_absoluteCenter_primePowSubgroup_mulEquiv`,
  `ZMGroup.not_exists_subgroup_five_sixteen_two_mulEquiv_five_eight_two`,
  `ZMGroup.characteristicPrimePowSubgroup`, `ZMGroup.characteristicPrimePowSubgroup_def`,
  `ZMGroup.characteristicPrimePowSubgroup_zero`,
  `ZMGroup.characteristicPrimePowSubgroup_of_ne_zero`,
  `ZMGroup.normal_characteristicPrimePowSubgroup`,
  `ZMGroup.characteristic_characteristicPrimePowSubgroup`,
  `ZMGroup.natCard_absoluteCenter_characteristicPrimePowSubgroup`,
  `ZMGroup.nonempty_absoluteCenter_characteristicPrimePowSubgroup_mulEquiv`.
- **Complete $L$-realisability of finite cyclic groups**:
  `Group.isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod`,
  `Group.isCompletelyRealisable_absoluteCenter_multiplicative_zmod`,
  `Group.isFiniteRealisable_absoluteCenter_multiplicative_zmod`,
  `Group.isRealisable_absoluteCenter_multiplicative_zmod`,
  `Group.isFiniteCompletelyRealisable_absoluteCenter_of_isCyclic`,
  `Group.isCompletelyRealisable_absoluteCenter_of_isCyclic`,
  `Group.isFiniteRealisable_absoluteCenter_of_isCyclic`,
  `Group.isRealisable_absoluteCenter_of_isCyclic`,
  `Group.isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod_twelve`.

## Source correspondence

- `main.tex` (`arXiv:2310.12372v1`):
  - Abstract (line 44) and Section 3 (lines 259–281):
    `Group.isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod`,
    `Group.isCompletelyRealisable_absoluteCenter_multiplicative_zmod`.
  - Section 1 (lines 99–101): `Group.isFiniteCompletelyRealisable_absoluteCenter_of_isCyclic`,
    `Group.isCompletelyRealisable_absoluteCenter_of_isCyclic`.
  - Section 3, lines 218–229 and 242–245: `ZMGroup.sqModStep_prime_pow_two_mul`,
    `ZMGroup.absoluteCenter_prime_pow_two_mul_eq_center`,
    `ZMGroup.natCard_absoluteCenter_prime_pow_two_mul`,
    `ZMGroup.nonempty_absoluteCenter_prime_pow_two_mul_mulEquiv`,
    `ZMGroup.exists_zmTriple_prime_pow_absoluteCenter_mulEquiv`.
  - Section 3, line 273: `ZMGroup.sqModStep_pow_prime_pow_sub`,
    `ZMGroup.natCard_absoluteCenter_primePowSubgroup`,
    `ZMGroup.nonempty_absoluteCenter_primePowSubgroup_mulEquiv`,
    `ZMGroup.characteristicPrimePowSubgroup`,
    `ZMGroup.characteristic_characteristicPrimePowSubgroup`,
    `ZMGroup.nonempty_absoluteCenter_characteristicPrimePowSubgroup_mulEquiv`.
-/

public section

universe u

namespace Papers.arxiv_2310_12372

/-! ### 1. Prime-Power Absolute Centers and Characteristic Intermediate Subgroups -/

namespace ZMGroup

/-- For a prime `q` and `o_p(r) = q ^ α`, the squared-order step `ZMGroup.sqModStep` on
`ZMGroup p (q ^ (2 * α)) r` equals `1`. -/
theorem sqModStep_prime_pow_two_mul {p q α r : ℕ} (hq : q.Prime)
    (ho : mulOrderMod p r = q ^ α) :
    sqModStep p (q ^ (2 * α)) r = 1 := by
  rw [sqModStep_def, ho, ← pow_mul, mul_comm α 2, Nat.gcd_self,
    Nat.div_self (pow_pos hq.pos (2 * α))]

/-- For primes `p` and `q`, `0 < α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup p (q ^ (2 * α)) r` coincides with its center. -/
theorem absoluteCenter_prime_pow_two_mul_eq_center {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) :
    Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r) =
      Subgroup.center (ZMGroup p (q ^ (2 * α)) r) := by
  have hn : 0 < q ^ (2 * α) := pow_pos hq.pos (2 * α)
  have hmr := isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have h2 := two_dvd_mulOrderMod_of_two_dvd_pow_two_mul hq hα ho
  rw [absoluteCenter_eq_zpowers_b_pow_of_two_dvd hp.pos hn hmr hrn h2,
    center_eq_zpowers_b_pow hp.pos hn hmr hrn, sqModStep_prime_pow_two_mul hq ho, mul_one]

/-- For primes `p` and `q`, `0 < α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup p (q ^ (2 * α)) r` has cardinality `q ^ α`. -/
theorem natCard_absoluteCenter_prime_pow_two_mul {p q α r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) :
    Nat.card ↥(Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r)) = q ^ α := by
  rw [absoluteCenter_prime_pow_two_mul_eq_center hp hq hα ho,
    natCard_center_prime_pow_two_mul hp hq hα ho]

/-- For primes `p` and `q`, `0 < α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup p (q ^ (2 * α)) r` is isomorphic to `Multiplicative (ZMod (q ^ α))`. -/
theorem nonempty_absoluteCenter_prime_pow_two_mul_mulEquiv {p q α r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hα : 0 < α) (ho : mulOrderMod p r = q ^ α) :
    Nonempty (↥(Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r)) ≃*
      Multiplicative (ZMod (q ^ α))) := by
  have hn : 0 < q ^ (2 * α) := pow_pos hq.pos (2 * α)
  have hqa : 0 < q ^ α := pow_pos hq.pos α
  have : NeZero (q ^ α) := ⟨hqa.ne'⟩
  have : IsCyclic ↥(Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r)) :=
    isCyclic_absoluteCenter hp.pos hn
      (isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho)
      (pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho)
  have hcard : Nat.card ↥(Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r)) =
      Nat.card (Multiplicative (ZMod (q ^ α))) := by
    rw [natCard_absoluteCenter_prime_pow_two_mul hp hq hα ho,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

/-- For every prime `q` and positive exponent `α`, there exist a prime `p` and a positive integer
`r` with `o_p(r) = q ^ α` such that `(p, q ^ (2 * α), r)` satisfies the ZM-triple and absolute
center cardinality conditions and `L(ZM(p, q ^ (2 * α), r)) ≃* Multiplicative (ZMod (q ^ α))`. -/
theorem exists_zmTriple_prime_pow_absoluteCenter_mulEquiv {q α : ℕ} (hq : q.Prime)
    (hα : 0 < α) :
    ∃ p r : ℕ,
      p.Prime ∧
      0 < r ∧
      mulOrderMod p r = q ^ α ∧
      p.Coprime (q ^ (2 * α)) ∧
      IsCoprime (p : ℤ) ((r : ℤ) - 1) ∧
      r ^ (q ^ (2 * α)) ≡ 1 [MOD p] ∧
      q ^ (2 * α) / (mulOrderMod p r * sqModStep p (q ^ (2 * α)) r).gcd (q ^ (2 * α)) = q ^ α ∧
      Nonempty (↥(Subgroup.absoluteCenter (ZMGroup p (q ^ (2 * α)) r)) ≃*
        Multiplicative (ZMod (q ^ α))) := by
  obtain ⟨p, r, hp, hr, ho⟩ := exists_prime_and_pos_mulOrderMod_eq_prime_pow hq hα
  have hmr := isCoprime_sub_one_of_mulOrderMod_eq_prime_pow hp hq hα ho
  have hrn := pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow ho
  have h2 := two_dvd_mulOrderMod_of_two_dvd_pow_two_mul hq hα ho
  refine ⟨p, r, hp, hr, ho, coprime_pow_two_mul_of_mulOrderMod_eq_prime_pow hp hq hα ho,
    hmr, hrn, ?_, nonempty_absoluteCenter_prime_pow_two_mul_mulEquiv hp hq hα ho⟩
  rw [← natCard_absoluteCenter_of_two_dvd hp.pos (pow_pos hq.pos _) hmr hrn h2,
    natCard_absoluteCenter_prime_pow_two_mul hp hq hα ho]

/-- For a prime `q`, `β ≤ α`, and `o_p(r) = q ^ α`, the squared-order step on the intermediate
ZM-group `ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β)))` equals `q ^ (α - β)`. -/
theorem sqModStep_pow_prime_pow_sub {p q α β r : ℕ} (hq : q.Prime) (hβα : β ≤ α)
    (ho : mulOrderMod p r = q ^ α) :
    sqModStep p (q ^ (α + β)) (r ^ (q ^ (α - β))) = q ^ (α - β) := by
  rw [sqModStep_def, mulOrderMod_pow_prime_pow_sub hq hβα ho, ← pow_mul, mul_comm β 2,
    Nat.gcd_eq_right (Nat.pow_dvd_pow q (by omega : 2 * β ≤ α + β)),
    show α + β = (α - β) + 2 * β by omega, pow_add,
    Nat.mul_div_cancel _ (pow_pos hq.pos (2 * β))]

/-- For primes `p` and `q`, `0 < β ≤ α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup.primePowSubgroup p q α β r` has cardinality `q ^ β`. -/
theorem natCard_absoluteCenter_primePowSubgroup {p q α β r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hβ : 0 < β) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Nat.card ↥(Subgroup.absoluteCenter ↥(primePowSubgroup p q α β r)) = q ^ β := by
  rw [Nat.card_congr (primePowSubgroupMulEquiv hp hq hβα ho).absoluteCenterCongr.toEquiv,
    natCard_absoluteCenter_of_two_dvd hp.pos (pow_pos hq.pos (α + β))
      (isCoprime_pow_prime_pow_sub_sub_one hp hq hβ hβα ho)
      (pow_prime_pow_sub_pow_add_modEq_one hβα ho)
      (two_dvd_mulOrderMod_pow_prime_pow_sub hq hβ hβα ho),
    mulOrderMod_pow_prime_pow_sub hq hβα ho, sqModStep_pow_prime_pow_sub hq hβα ho,
    ← pow_add, show β + (α - β) = α by omega,
    Nat.gcd_eq_left (Nat.pow_dvd_pow q (Nat.le_add_right α β)),
    pow_add, Nat.mul_div_cancel_left _ (pow_pos hq.pos α)]

/-- For primes `p` and `q`, `0 < β ≤ α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup.primePowSubgroup p q α β r` is isomorphic to `Multiplicative (ZMod (q ^ β))`. -/
theorem nonempty_absoluteCenter_primePowSubgroup_mulEquiv {p q α β r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hβ : 0 < β) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Nonempty (↥(Subgroup.absoluteCenter ↥(primePowSubgroup p q α β r)) ≃*
      Multiplicative (ZMod (q ^ β))) := by
  have : NeZero (q ^ β) := ⟨(pow_pos hq.pos β).ne'⟩
  have : IsCyclic ↥(Subgroup.absoluteCenter ↥(primePowSubgroup p q α β r)) :=
    isCyclic_absoluteCenter_subgroup hp hq (lt_of_lt_of_le hβ hβα) ho
      (primePowSubgroup p q α β r)
  have hcard : Nat.card ↥(Subgroup.absoluteCenter ↥(primePowSubgroup p q α β r)) =
      Nat.card (Multiplicative (ZMod (q ^ β))) := by
    rw [natCard_absoluteCenter_primePowSubgroup hp hq hβ hβα ho,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  exact ⟨mulEquivOfCyclicCardEq hcard⟩

private lemma natCard_center_congr {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Nat.card ↥(Subgroup.center G₁) = Nat.card ↥(Subgroup.center G₂) :=
  Nat.card_congr ((e.subgroupMap (Subgroup.center G₁)).trans
    (MulEquiv.subgroupCongr (Subgroup.map_center_eq e))).toEquiv

private lemma natCard_center_five_eight_two :
    Nat.card ↥(Subgroup.center (ZMGroup 5 8 2)) = 2 := by
  have hrn8 : 2 ^ 8 ≡ 1 [MOD 5] := by decide
  rw [natCard_center (by decide) (by decide) ⟨0, 1, by norm_num⟩ hrn8, mulOrderMod_five_two]

private lemma natCard_center_five_eight_four :
    Nat.card ↥(Subgroup.center (ZMGroup 5 8 4)) = 4 := by
  have ho : mulOrderMod 5 2 = 2 ^ 2 := mulOrderMod_five_two
  have hrn8_4 : 4 ^ 8 ≡ 1 [MOD 5] :=
    pow_prime_pow_sub_pow_add_modEq_one (by decide : 1 ≤ 2) ho
  have ho4 : mulOrderMod 5 4 = 2 :=
    mulOrderMod_pow_prime_pow_sub Nat.prime_two (by decide : 1 ≤ 2) ho
  rw [natCard_center (by decide) (by decide) ⟨2, -3, by norm_num⟩ hrn8_4, ho4]

private lemma index_eq_two_of_mulEquiv_five_eight_two
    {S : Subgroup (ZMGroup 5 16 2)} (e : ↥S ≃* ZMGroup 5 8 2) :
    S.index = 2 := by
  have hrn8 : 2 ^ 8 ≡ 1 [MOD 5] := by decide
  have hrn16 : 2 ^ 16 ≡ 1 [MOD 5] :=
    pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow (q := 2) (α := 2) mulOrderMod_five_two
  have hcardS : Nat.card ↥S = 40 := by
    rw [Nat.card_congr e.toEquiv, natCard 5 8 2 (by decide) hrn8]
  have hcardG : Nat.card (ZMGroup 5 16 2) = 80 :=
    natCard 5 16 2 (by decide) hrn16
  have hlag := Subgroup.card_mul_index S
  rw [hcardS, hcardG] at hlag
  omega

private lemma exists_normal_subgroup_card_forty_mulEquiv_five_eight_four :
    ∃ P : Subgroup (ZMGroup 5 16 2),
      P.Normal ∧ Nat.card ↥P = 40 ∧ Nonempty (↥P ≃* ZMGroup 5 8 4) := by
  have hp : Nat.Prime 5 := Nat.prime_five
  have hq : Nat.Prime 2 := Nat.prime_two
  have ho : mulOrderMod 5 2 = 2 ^ 2 := mulOrderMod_five_two
  have h1 : ∃ P : Subgroup (ZMGroup 5 (2 ^ (2 * 2)) 2),
      P.Normal ∧ Nat.card ↥P = 5 * 2 ^ (2 + 1) ∧
      Nonempty (↥P ≃* ZMGroup 5 (2 ^ (2 + 1)) (2 ^ (2 ^ (2 - 1)))) :=
    ⟨primePowSubgroup 5 2 2 1 2, normal_primePowSubgroup 5 hq 2 1 2,
      natCard_primePowSubgroup hp hq (by decide : 1 ≤ 2) ho,
      ⟨primePowSubgroupMulEquiv hp hq (by decide : 1 ≤ 2) ho⟩⟩
  have h16 : 2 ^ (2 * 2) = 16 := rfl
  have h8 : 2 ^ (2 + 1) = 8 := rfl
  have h4 : 2 ^ (2 ^ (2 - 1)) = 4 := rfl
  rw [h16, h8, h4] at h1
  exact h1

/-- `ZMGroup 5 16 2` contains no subgroup isomorphic to `ZMGroup 5 8 2` (witnessing at
`(p, q, α, β, r) = (5, 2, 2, 1, 2)` with `β = 1 > 0` that the intermediate subgroup of order
`p * q ^ (α + β)` is of type `ZMGroup p (q ^ (α + β)) (r ^ (q ^ (α - β)))` rather than
`ZMGroup p (q ^ (α + β)) r`). -/
theorem not_exists_subgroup_five_sixteen_two_mulEquiv_five_eight_two :
    ¬ ∃ S : Subgroup (ZMGroup 5 16 2), Nonempty (S ≃* ZMGroup 5 8 2) := by
  rintro ⟨S, ⟨e⟩⟩
  have hrn8 : 2 ^ 8 ≡ 1 [MOD 5] := by decide
  have hrn16 : 2 ^ 16 ≡ 1 [MOD 5] :=
    pow_pow_two_mul_modEq_one_of_mulOrderMod_eq_prime_pow (q := 2) (α := 2) mulOrderMod_five_two
  have : Finite (ZMGroup 5 16 2) := finite (by decide) (by decide) hrn16
  have : IsZGroup (ZMGroup 5 16 2) := isZGroup (by decide) (by decide) (by decide) hrn16
  have hcardS : Nat.card ↥S = 40 := by
    rw [Nat.card_congr e.toEquiv, natCard 5 8 2 (by decide) hrn8]
  have : S.Normal := Subgroup.normal_of_index_eq_two (index_eq_two_of_mulEquiv_five_eight_two e)
  obtain ⟨P, hPN, hcardP, ⟨eP⟩⟩ := exists_normal_subgroup_card_forty_mulEquiv_five_eight_four
  have hSP : S = P := IsZGroup.eq_of_normal_of_natCard_eq (hcardS.trans hcardP.symm)
  have hcardZ := natCard_center_congr (e.symm.trans ((MulEquiv.subgroupCongr hSP).trans eP))
  have h24 : (2 : ℕ) = 4 := natCard_center_five_eight_two.symm.trans
    (hcardZ.trans natCard_center_five_eight_four)
  omega

/-- Characteristic subgroup of `ZMGroup p (q ^ (2 * α)) r` realizing the cyclic absolute center
of order `q ^ β` for `0 ≤ β ≤ α`: the trivial subgroup `⊥` when `β = 0`, and
`ZMGroup.primePowSubgroup p q α β r` when `0 < β`. -/
@[expose] def characteristicPrimePowSubgroup (p q α β r : ℕ) :
    Subgroup (ZMGroup p (q ^ (2 * α)) r) :=
  if β = 0 then ⊥ else primePowSubgroup p q α β r

/-- Definitional equality for `ZMGroup.characteristicPrimePowSubgroup`. -/
theorem characteristicPrimePowSubgroup_def (p q α β r : ℕ) :
    characteristicPrimePowSubgroup p q α β r =
      if β = 0 then ⊥ else primePowSubgroup p q α β r := rfl

/-- At `β = 0`, `ZMGroup.characteristicPrimePowSubgroup` is the trivial subgroup `⊥`. -/
@[simp, grind =]
theorem characteristicPrimePowSubgroup_zero (p q α r : ℕ) :
    characteristicPrimePowSubgroup p q α 0 r = ⊥ := rfl

/-- For `β ≠ 0`, `ZMGroup.characteristicPrimePowSubgroup p q α β r` coincides with
`ZMGroup.primePowSubgroup p q α β r`. -/
theorem characteristicPrimePowSubgroup_of_ne_zero (p q α : ℕ) {β : ℕ} (hβ : β ≠ 0) (r : ℕ) :
    characteristicPrimePowSubgroup p q α β r = primePowSubgroup p q α β r :=
  ite_eq_right hβ

/-- Normality of `ZMGroup.characteristicPrimePowSubgroup p q α β r` inside
`ZMGroup p (q ^ (2 * α)) r` for any prime `q`. -/
theorem normal_characteristicPrimePowSubgroup (p : ℕ) {q : ℕ} (hq : q.Prime) (α β r : ℕ) :
    (characteristicPrimePowSubgroup p q α β r).Normal := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [characteristicPrimePowSubgroup_zero]
    infer_instance
  · rw [characteristicPrimePowSubgroup_of_ne_zero p q α hβ r]
    exact normal_primePowSubgroup p hq α β r

/-- Characteristicity of `ZMGroup.characteristicPrimePowSubgroup p q α β r` inside
`ZMGroup p (q ^ (2 * α)) r` when `p, q` are prime, `β ≤ α`, and `o_p(r) = q ^ α`. -/
theorem characteristic_characteristicPrimePowSubgroup {p q α β r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    (characteristicPrimePowSubgroup p q α β r).Characteristic := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [characteristicPrimePowSubgroup_zero]
    infer_instance
  · rw [characteristicPrimePowSubgroup_of_ne_zero p q α hβ r]
    exact characteristic_primePowSubgroup hp hq
      (lt_of_lt_of_le (Nat.pos_of_ne_zero hβ) hβα) β ho

/-- For primes `p` and `q`, `β ≤ α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup.characteristicPrimePowSubgroup p q α β r` has cardinality `q ^ β`. -/
theorem natCard_absoluteCenter_characteristicPrimePowSubgroup {p q α β r : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Nat.card ↥(Subgroup.absoluteCenter ↥(characteristicPrimePowSubgroup p q α β r)) = q ^ β := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [characteristicPrimePowSubgroup_zero, pow_zero,
      Subgroup.absoluteCenter_eq_bot_of_subsingleton, Subgroup.card_bot]
  · rw [characteristicPrimePowSubgroup_of_ne_zero p q α hβ r]
    exact natCard_absoluteCenter_primePowSubgroup hp hq (Nat.pos_of_ne_zero hβ) hβα ho

/-- For primes `p` and `q`, `β ≤ α`, and `o_p(r) = q ^ α`, the absolute center of
`ZMGroup.characteristicPrimePowSubgroup p q α β r` is isomorphic to
`Multiplicative (ZMod (q ^ β))`. -/
theorem nonempty_absoluteCenter_characteristicPrimePowSubgroup_mulEquiv {p q α β r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hβα : β ≤ α) (ho : mulOrderMod p r = q ^ α) :
    Nonempty (↥(Subgroup.absoluteCenter ↥(characteristicPrimePowSubgroup p q α β r)) ≃*
      Multiplicative (ZMod (q ^ β))) := by
  rcases eq_or_ne β 0 with rfl | hβ
  · rw [characteristicPrimePowSubgroup_zero, pow_zero]
    have hcard : Nat.card ↥(Subgroup.absoluteCenter ↥(⊥ : Subgroup (ZMGroup p (q ^ (2 * α)) r))) =
        Nat.card (Multiplicative (ZMod 1)) := by
      rw [Subgroup.absoluteCenter_eq_bot_of_subsingleton, Subgroup.card_bot,
        Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    exact ⟨mulEquivOfCyclicCardEq hcard⟩
  · rw [characteristicPrimePowSubgroup_of_ne_zero p q α hβ r]
    exact nonempty_absoluteCenter_primePowSubgroup_mulEquiv hp hq (Nat.pos_of_ne_zero hβ) hβα ho

end ZMGroup

/-! ### 2. Complete $L$-Realisability of All Finite Cyclic Groups -/

namespace Group

private def multiplicativePiMulEquiv {ι : Type*} (A : ι → Type*) [∀ i, AddGroup (A i)] :
    Multiplicative (∀ i, A i) ≃* ∀ i, Multiplicative (A i) where
  toFun x i := Multiplicative.ofAdd (x.toAdd i)
  invFun y := Multiplicative.ofAdd fun i ↦ (y i).toAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

private def piUnivSubgroupSymmMulEquiv {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]
    (K : ∀ i, Subgroup (M i)) : (∀ i, ↥(K i)) ≃* ↥(Subgroup.pi Set.univ K) where
  toFun y := ⟨fun i ↦ (y i).1, fun i _ ↦ (y i).2⟩
  invFun x i := ⟨x.1 i, x.2 i (Set.mem_univ i)⟩
  left_inv _ := funext fun _ ↦ Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_mul' _ _ := rfl

private noncomputable def multiplicativeZModProdMulEquiv {k : ℕ} (a : Fin k → ℕ)
    (ha_cop : Pairwise fun i j ↦ Nat.Coprime (a i) (a j)) {N : ℕ} (hprod : (∏ i, a i) = N) :
    Multiplicative (ZMod N) ≃* ∀ i : Fin k, Multiplicative (ZMod (a i)) :=
  (((ZMod.ringEquivCongr hprod.symm).trans
      (ZMod.prodEquivPi a ha_cop)).toAddEquiv.toMultiplicative).trans
    (multiplicativePiMulEquiv fun i ↦ ZMod (a i))

/-- Every concrete finite cyclic group `Multiplicative (ZMod N)` (`N ≠ 0`) is finitely completely
`$L$-realisable`. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod (N : ℕ) [NeZero N] :
    IsFiniteCompletelyRealisable absoluteCenterConstruction (Multiplicative (ZMod N)) := by
  have hN : N ≠ 0 := NeZero.ne N
  let k : ℕ := N.primeFactors.card
  let eF : Fin k ≃ ↥N.primeFactors :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe N.primeFactors)).symm
  let q : Fin k → ℕ := fun i ↦ (eF i).1
  let α : Fin k → ℕ := fun i ↦ N.factorization (q i)
  have hq : ∀ i, (q i).Prime := fun i ↦ Nat.prime_of_mem_primeFactors (eF i).2
  have hα : ∀ i, 0 < α i := fun i ↦
    Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization N ▸ (eF i).2))
  have hq_ne : Pairwise fun i j ↦ q i ≠ q j :=
    fun _ _ hij ↦ Subtype.ext_iff.not.mp (eF.injective.ne hij)
  have hqa_pos : ∀ i, 0 < q i ^ α i := fun i ↦ pow_pos (hq i).pos (α i)
  have hqa_cop : Pairwise fun i j ↦ Nat.Coprime (q i ^ α i) (q j ^ α j) :=
    fun i j hij ↦ (((Nat.coprime_primes (hq i) (hq j)).mpr (hq_ne hij)).pow_left _).pow_right _
  have hprod : (∏ i : Fin k, q i ^ α i) = N :=
    (Fintype.prod_equiv eF (fun i ↦ q i ^ α i)
      (fun p : ↥N.primeFactors ↦ (p : ℕ) ^ N.factorization (p : ℕ)) (fun _ ↦ rfl)).trans
      (Nat.prod_primeFactors_coe_pow_factorization hN).symm
  let M : Fin k → Type := fun i ↦ Multiplicative (ZMod (q i ^ α i))
  let eCRT : Multiplicative (ZMod N) ≃* ∀ i, M i :=
    multiplicativeZModProdMulEquiv (fun i ↦ q i ^ α i) hqa_cop hprod
  have hcardM : ∀ i, Nat.card (M i) = q i ^ α i := fun i ↦ by
    have : NeZero (q i ^ α i) := ⟨(hqa_pos i).ne'⟩
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hcopM : Pairwise fun i j ↦ Nat.Coprime (Nat.card (M i)) (Nat.card (M j)) := by
    intro i j hij
    rw [hcardM i, hcardM j]
    exact hqa_cop hij
  obtain ⟨p, r, hp_inj, hp, hpq, _, ho⟩ :=
    ZMGroup.exists_distinct_primes_and_pos_mulOrderMod_eq_prime_pow q α hq hα
  let H : Fin k → Type := fun i ↦ ZMGroup (p i) (q i ^ (2 * α i)) (r i)
  have : ∀ i, Finite (H i) := fun i ↦ ZMGroup.finite_prime_pow_two_mul (hp i) (hq i) (ho i)
  have hcopH : Pairwise fun i j ↦ Nat.Coprime (Nat.card (H i)) (Nat.card (H j)) :=
    ZMGroup.pairwise_coprime_natCard_prime_pow_two_mul hp_inj hq_ne hp hq hpq ho
  refine isFiniteCompletelyRealisable_absoluteCenter_of_coprime_pi (H := H) hcopH ?_ ?_ ?_
  · have hfactor : ∀ i, Nonempty (M i ≃* ↥(Subgroup.absoluteCenter (H i))) := fun i ↦ by
      obtain ⟨φ⟩ :=
        ZMGroup.nonempty_absoluteCenter_prime_pow_two_mul_mulEquiv (hp i) (hq i) (hα i) (ho i)
      exact ⟨φ.symm⟩
    exact ⟨eCRT.trans (MulEquiv.piCongrRight fun i ↦ Classical.choice (hfactor i))⟩
  · intro G₁
    let G₁' : Subgroup (∀ i, M i) := G₁.map eCRT.toMonoidHom
    let K : ∀ i, Subgroup (M i) := fun i ↦ G₁'.map (Pi.evalMonoidHom M i)
    have hK_real : ∀ i, ∃ Sᵢ : Subgroup (H i),
        Nonempty (↥(K i) ≃* ↥(Subgroup.absoluteCenter ↥Sᵢ)) := fun i ↦ by
      have : NeZero (q i ^ α i) := ⟨(hqa_pos i).ne'⟩
      have hdvd : Nat.card ↥(K i) ∣ q i ^ α i :=
        (Subgroup.card_subgroup_dvd_card (K i)).trans (by rw [hcardM i])
      obtain ⟨β, hβα, hcardK⟩ := (Nat.dvd_prime_pow (hq i)).mp hdvd
      have : NeZero (q i ^ β) := ⟨(pow_pos (hq i).pos β).ne'⟩
      obtain ⟨φ⟩ := ZMGroup.nonempty_absoluteCenter_characteristicPrimePowSubgroup_mulEquiv
        (hp i) (hq i) hβα (ho i)
      have hcard_eq : Nat.card ↥(K i) = Nat.card (Multiplicative (ZMod (q i ^ β))) := by
        rw [hcardK, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
      exact ⟨ZMGroup.characteristicPrimePowSubgroup (p i) (q i) (α i) β (r i),
        ⟨(mulEquivOfCyclicCardEq hcard_eq).trans φ.symm⟩⟩
    choose S hS using hK_real
    refine ⟨S, ⟨((eCRT.subgroupMap G₁).trans
      (Subgroup.piSubgroupMulEquivOfCoprime hcopM G₁')).trans
      (MulEquiv.piCongrRight fun i ↦ Classical.choice (hS i))⟩⟩
  · intro T
    have hT_sub : ∀ i, ∃ Kᵢ : Subgroup (M i),
        Nonempty (↥(Subgroup.absoluteCenter ↥(T i)) ≃* ↥Kᵢ) := fun i ↦
      ZMGroup.exists_subgroup_zmod_mulEquiv_absoluteCenter_subgroup
        (hp i) (hq i) (hα i) (ho i) (T i)
    choose K hK using hT_sub
    let Kprod : Subgroup (∀ i, M i) := Subgroup.pi Set.univ K
    refine ⟨Kprod.map eCRT.symm.toMonoidHom,
      ⟨((MulEquiv.piCongrRight fun i ↦ Classical.choice (hK i)).trans
        (piUnivSubgroupSymmMulEquiv K)).trans (eCRT.symm.subgroupMap Kprod)⟩⟩

/-- Every concrete finite cyclic group `Multiplicative (ZMod N)` (`N ≠ 0`) is completely
`$L$-realisable`. -/
theorem isCompletelyRealisable_absoluteCenter_multiplicative_zmod (N : ℕ) [NeZero N] :
    IsCompletelyRealisable absoluteCenterConstruction (Multiplicative (ZMod N)) :=
  (isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod N).isCompletelyRealisable

/-- Every concrete finite cyclic group `Multiplicative (ZMod N)` (`N ≠ 0`) occurs as the absolute
center of a finite group. -/
theorem isFiniteRealisable_absoluteCenter_multiplicative_zmod (N : ℕ) [NeZero N] :
    IsFiniteRealisable absoluteCenterConstruction (Multiplicative (ZMod N)) :=
  (isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod N).isFiniteRealisable

/-- Every concrete finite cyclic group `Multiplicative (ZMod N)` (`N ≠ 0`) is `$L$-realisable`. -/
theorem isRealisable_absoluteCenter_multiplicative_zmod (N : ℕ) [NeZero N] :
    IsRealisable absoluteCenterConstruction (Multiplicative (ZMod N)) :=
  (isFiniteRealisable_absoluteCenter_multiplicative_zmod N).isRealisable

/-- Every finite cyclic group is finitely completely `$L$-realisable`. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_of_isCyclic (G : Type u) [Group G] [Finite G]
    [IsCyclic G] : IsFiniteCompletelyRealisable absoluteCenterConstruction G := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  exact isFiniteCompletelyRealisable_absoluteCenter_of_mulEquiv
    (zmodCyclicMulEquiv ‹IsCyclic G›).symm
    (isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod (Nat.card G))

/-- Every finite cyclic group is completely `$L$-realisable`. -/
theorem isCompletelyRealisable_absoluteCenter_of_isCyclic (G : Type u) [Group G] [Finite G]
    [IsCyclic G] : IsCompletelyRealisable absoluteCenterConstruction G :=
  (isFiniteCompletelyRealisable_absoluteCenter_of_isCyclic G).isCompletelyRealisable

/-- Every finite cyclic group occurs as the absolute center of a finite group. -/
theorem isFiniteRealisable_absoluteCenter_of_isCyclic (G : Type u) [Group G] [Finite G]
    [IsCyclic G] : IsFiniteRealisable absoluteCenterConstruction G :=
  (isFiniteCompletelyRealisable_absoluteCenter_of_isCyclic G).isFiniteRealisable

/-- Every finite cyclic group is `$L$-realisable`. -/
theorem isRealisable_absoluteCenter_of_isCyclic (G : Type u) [Group G] [Finite G] [IsCyclic G] :
    IsRealisable absoluteCenterConstruction G :=
  (isFiniteRealisable_absoluteCenter_of_isCyclic G).isRealisable

/-- Composite intended-domain sanity check: `Multiplicative (ZMod 12)` ($C_{12} \simeq C_4 \times
C_3$, exercising distinct prime factors with prime-power exponent $\alpha = 2 > 1$) is finitely
completely `$L$-realisable`. -/
theorem isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod_twelve :
    IsFiniteCompletelyRealisable absoluteCenterConstruction (Multiplicative (ZMod 12)) :=
  isFiniteCompletelyRealisable_absoluteCenter_multiplicative_zmod 12

end Group

end Papers.arxiv_2310_12372

end
