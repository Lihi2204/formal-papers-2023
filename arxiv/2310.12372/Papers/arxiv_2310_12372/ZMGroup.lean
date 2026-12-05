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

public import PaperLib.GroupTheory.Automorphism.Outer
public import PaperLib.GroupTheory.SpecificGroups.SplitMetacyclic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.GroupTheory.SpecificGroups.ZGroup

import Mathlib.GroupTheory.SchurZassenhaus

/-!
# ZM-Groups, Metacyclic Normal Forms, and Huppert's Classification of Finite Z-Groups

Group-theoretic structure of ZM-groups (finite groups whose Sylow subgroups are all cyclic) from
Georgiana Fasolă and Marius Tărnăuceanu, *On groups occurring as absolute centers of finite groups*
(`arXiv:2310.12372v1`), together with Huppert's classification and characteristicity of normal
subgroups of finite Z-groups:
1. Presentation $\mathrm{ZM}(m, n, r)$ (`ZMGroup`), universal lift, and $[u]_r$ (`ZMGroup.geomSum`).
2. Multiplicative order $d = o_m(r)$ (`ZMGroup.mulOrderMod`) and divisibility $m \mid [d s]_r$.
3. Explicit isomorphism `ZMGroup.equivSplitMetacyclic`, order $m n$, and normal form $g = b^u a^v$.
4. Derived subgroup $\langle a \rangle$, abelianization $C_n$, center $\langle b^d \rangle$,
   $|\mathrm{Inn}| = m d$, `IsZGroup.iff_exists_zmGroup_mulEquiv`, and
   `IsZGroup.characteristic_of_normal`.

## Main declarations

* `ZMGroup.relators`, `ZMGroup`, `ZMGroup.a`, `ZMGroup.b`, `ZMGroup.lift`, `ZMGroup.hom_ext`.
* `ZMGroup.geomSum`, `ZMGroup.b_pow_mul_a_pow_mul`, `ZMGroup.b_pow_mul_a_pow_pow`.
* `ZMGroup.mulOrderMod`, `ZMGroup.isLeast_mulOrderMod`,
  `ZMGroup.dvd_geomSum_mul_of_mulOrderMod_dvd`.
* `ZMGroup.conjUnit`, `ZMGroup.equivSplitMetacyclic`, `ZMGroup.natCard`,
  `ZMGroup.b_pow_mul_a_pow_eq_iff`, `ZMGroup.existsUnique_b_pow_mul_a_pow`.
* `ZMGroup.isZGroup`, `IsZGroup.iff_exists_zmGroup_mulEquiv`, `ZMGroup.commutator_eq_zpowers_a`,
  `ZMGroup.quotientZPowersAMulEquiv`, `ZMGroup.abelianizationMulEquiv`,
  `ZMGroup.center_eq_zpowers_b_pow`, `ZMGroup.natCard_center`, `ZMGroup.natCard_innerAut`,
  `IsZGroup.eq_of_normal_of_natCard_eq`, `IsZGroup.characteristic_of_normal`.

## Source correspondence

* `main.tex` (`arXiv:2310.12372v1`): Section 1 (lines 103–117),
  Section 2 (lines 140–142, 149, 214), and Section 3 (line 273).
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2310_12372

/-! ### 1. Presentation Carrier, Universal Property, and Geometric-Sum Calculus -/

/-- Defining relator set $\{a^m,\, b^n,\, b^{-1} a b a^{-r}\} \subseteq F_2$ for `ZMGroup m n r`. -/
@[expose] def ZMGroup.relators (m n r : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,
    (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ r)⁻¹}

/-- Unfolding equation for `ZMGroup.relators`. -/
theorem ZMGroup.relators_def (m n r : ℕ) :
    ZMGroup.relators m n r = {FreeGroup.of 0 ^ m, FreeGroup.of 1 ^ n,
      (FreeGroup.of 1)⁻¹ * FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0 ^ r)⁻¹} := rfl

/-- The presented group $\mathrm{ZM}(m, n, r) = \langle a, b \mid a^m = b^n = 1,\,
b^{-1} a b = a^r \rangle$. -/
@[expose] def ZMGroup (m n r : ℕ) : Type := PresentedGroup (ZMGroup.relators m n r)

namespace ZMGroup

/-- Group structure on `ZMGroup m n r` inherited from `PresentedGroup`. -/
instance instGroup (m n r : ℕ) : Group (ZMGroup m n r) :=
  inferInstanceAs (Group (PresentedGroup (relators m n r)))
/-- Default identity inhabitant of `ZMGroup m n r`. -/
instance instInhabited (m n r : ℕ) : Inhabited (ZMGroup m n r) := ⟨1⟩

/-- Canonical normal-base generator $a$ of `ZMGroup m n r`. -/
@[expose] def a (m n r : ℕ) : ZMGroup m n r := PresentedGroup.of 0
theorem a_def (m n r : ℕ) : a m n r = PresentedGroup.of (rels := relators m n r) 0 := rfl
/-- Canonical acting generator $b$ of `ZMGroup m n r`. -/
@[expose] def b (m n r : ℕ) : ZMGroup m n r := PresentedGroup.of 1
theorem b_def (m n r : ℕ) : b m n r = PresentedGroup.of (rels := relators m n r) 1 := rfl

@[simp, grind =] theorem a_pow_m (m n r : ℕ) : a m n r ^ m = 1 := by
  change (PresentedGroup.mk (relators m n r) (FreeGroup.of 0)) ^ m = 1
  rw [← map_pow]; exact PresentedGroup.one_of_mem (by simp [relators_def])
@[simp, grind =] theorem b_pow_n (m n r : ℕ) : b m n r ^ n = 1 := by
  change (PresentedGroup.mk (relators m n r) (FreeGroup.of 1)) ^ n = 1
  rw [← map_pow]; exact PresentedGroup.one_of_mem (by simp [relators_def])

/-- Defining conjugation relation $b^{-1} a b = a^r$ in `ZMGroup m n r`. -/
theorem b_inv_mul_a_mul_b (m n r : ℕ) : (b m n r)⁻¹ * a m n r * b m n r = a m n r ^ r := by
  apply eq_of_mul_inv_eq_one
  change (PresentedGroup.mk (relators m n r) (FreeGroup.of 1))⁻¹ *
      PresentedGroup.mk (relators m n r) (FreeGroup.of 0) *
      PresentedGroup.mk (relators m n r) (FreeGroup.of 1) *
      ((PresentedGroup.mk (relators m n r) (FreeGroup.of 0)) ^ r)⁻¹ = 1
  rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, ← map_inv, ← map_mul]
  exact PresentedGroup.one_of_mem (by simp [relators_def])

/-- Congruent exponents modulo $m$ yield equal powers of $a$ in `ZMGroup m n r`. -/
theorem a_pow_eq_of_modEq {m n r v₁ v₂ : ℕ} (hv : v₁ ≡ v₂ [MOD m]) :
    a m n r ^ v₁ = a m n r ^ v₂ := by
  have hmod : ∀ v, a m n r ^ (v % m) = a m n r ^ v := fun v ↦ by
    conv_rhs => rw [← Nat.div_add_mod v m, pow_add, pow_mul, a_pow_m, one_pow, one_mul]
  rw [← hmod v₁, hv, hmod v₂]
/-- Congruent exponents modulo $n$ yield equal powers of $b$ in `ZMGroup m n r`. -/
theorem b_pow_eq_of_modEq {m n r u₁ u₂ : ℕ} (hu : u₁ ≡ u₂ [MOD n]) :
    b m n r ^ u₁ = b m n r ^ u₂ := by
  have hmod : ∀ u, b m n r ^ (u % n) = b m n r ^ u := fun u ↦ by
    conv_rhs => rw [← Nat.div_add_mod u n, pow_add, pow_mul, b_pow_n, one_pow, one_mul]
  rw [← hmod u₁, hu, hmod u₂]

/-- Universal property of `ZMGroup m n r`: any pair `ga, gb : G` satisfying `ga ^ m = 1`,
`gb ^ n = 1`, and `gb⁻¹ * ga * gb = ga ^ r` induces a homomorphism `ZMGroup m n r →* G`. -/
def lift {G : Type*} [Group G] (m n r : ℕ) (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) : ZMGroup m n r →* G :=
  PresentedGroup.toGroup (f := fun i : Fin 2 ↦ if i = 0 then ga else gb) (by
    rintro w hw; rw [relators_def] at hw; rcases hw with rfl | rfl | rfl
    · simpa using ha
    · simpa using hb
    · simpa [mul_inv_eq_one] using hrel)
@[simp, grind =] theorem lift_a {G : Type*} [Group G] (m n r : ℕ) (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) :
    lift m n r ga gb ha hb hrel (a m n r) = ga := PresentedGroup.toGroup.of _
@[simp, grind =] theorem lift_b {G : Type*} [Group G] (m n r : ℕ) (ga gb : G)
    (ha : ga ^ m = 1) (hb : gb ^ n = 1) (hrel : gb⁻¹ * ga * gb = ga ^ r) :
    lift m n r ga gb ha hb hrel (b m n r) = gb := PresentedGroup.toGroup.of _

/-- Group homomorphisms out of `ZMGroup m n r` are determined by their values on `a` and `b`. -/
@[ext] theorem hom_ext {G : Type*} [Group G] {m n r : ℕ} {φ₁ φ₂ : ZMGroup m n r →* G}
    (ha : φ₁ (a m n r) = φ₂ (a m n r)) (hb : φ₁ (b m n r) = φ₂ (b m n r)) : φ₁ = φ₂ :=
  PresentedGroup.ext (Fin.forall_fin_two.mpr ⟨ha, hb⟩)
/-- Group automorphisms of `ZMGroup m n r` are determined by their values on `a` and `b`. -/
theorem mulAut_ext {m n r : ℕ} {φ₁ φ₂ : MulAut (ZMGroup m n r)}
    (ha : φ₁ (a m n r) = φ₂ (a m n r)) (hb : φ₁ (b m n r) = φ₂ (b m n r)) : φ₁ = φ₂ :=
  MulEquiv.toMonoidHom_injective (hom_ext ha hb)

/-- The generators `a` and `b` generate `ZMGroup m n r`. -/
theorem closure_a_b (m n r : ℕ) :
    Subgroup.closure ({a m n r, b m n r} : Set (ZMGroup m n r)) = ⊤ :=
  eq_top_iff.mpr fun g _ ↦ PresentedGroup.generated_by (relators m n r) _
    (Fin.forall_fin_two.mpr ⟨Subgroup.subset_closure (Set.mem_insert _ _),
      Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩) g

/-- Iterated conjugation of `a` by `b ^ u`: $(b^u)^{-1} a b^u = a^{r^u}$. -/
theorem b_pow_inv_mul_a_mul_b_pow (m n r u : ℕ) :
    (b m n r ^ u)⁻¹ * a m n r * b m n r ^ u = a m n r ^ (r ^ u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    have hconj := map_pow (MulAut.conj (b m n r)⁻¹) (a m n r) (r ^ u)
    simp only [MulAut.conj_apply, inv_inv] at hconj
    calc (b m n r ^ (u + 1))⁻¹ * a m n r * b m n r ^ (u + 1)
        = (b m n r)⁻¹ * ((b m n r ^ u)⁻¹ * a m n r * b m n r ^ u) * b m n r := by
            rw [pow_succ]; group
      _ = a m n r ^ (r ^ (u + 1)) := by rw [ih, hconj, b_inv_mul_a_mul_b, ← pow_mul, pow_succ']

/-- Commuting powers of `a` past powers of `b`: $a^v b^u = b^u a^{v r^u}$. -/
theorem a_pow_mul_b_pow (m n r v u : ℕ) :
    a m n r ^ v * b m n r ^ u = b m n r ^ u * a m n r ^ (v * r ^ u) := by
  have hconj := map_pow (MulAut.conj (b m n r ^ u)⁻¹) (a m n r) v
  simp only [MulAut.conj_apply, inv_inv] at hconj
  rw [b_pow_inv_mul_a_mul_b_pow, ← pow_mul, mul_comm (r ^ u) v] at hconj
  calc a m n r ^ v * b m n r ^ u
      = b m n r ^ u * ((b m n r ^ u)⁻¹ * a m n r ^ v * b m n r ^ u) := by group
    _ = b m n r ^ u * a m n r ^ (v * r ^ u) := by rw [hconj]

/-- Word product $(b^{u_1} a^{v_1})(b^{u_2} a^{v_2}) = b^{u_1 + u_2} a^{v_1 r^{u_2} + v_2}$. -/
theorem b_pow_mul_a_pow_mul (m n r u₁ v₁ u₂ v₂ : ℕ) :
    (b m n r ^ u₁ * a m n r ^ v₁) * (b m n r ^ u₂ * a m n r ^ v₂) =
      b m n r ^ (u₁ + u₂) * a m n r ^ (v₁ * r ^ u₂ + v₂) := by
  calc (b m n r ^ u₁ * a m n r ^ v₁) * (b m n r ^ u₂ * a m n r ^ v₂)
      = b m n r ^ u₁ * (a m n r ^ v₁ * b m n r ^ u₂) * a m n r ^ v₂ := by group
    _ = (b m n r ^ u₁ * b m n r ^ u₂) * (a m n r ^ (v₁ * r ^ u₂) * a m n r ^ v₂) := by
          rw [a_pow_mul_b_pow]; group
    _ = b m n r ^ (u₁ + u₂) * a m n r ^ (v₁ * r ^ u₂ + v₂) := by rw [← pow_add, ← pow_add]

/-- Geometric sum $[u]_r = \sum_{i = 0}^{u - 1} r^i$. -/
@[expose] def geomSum (r u : ℕ) : ℕ := ∑ i ∈ Finset.range u, r ^ i
theorem geomSum_def (r u : ℕ) : geomSum r u = ∑ i ∈ Finset.range u, r ^ i := rfl
@[simp, grind =] theorem geomSum_zero (r : ℕ) : geomSum r 0 = 0 := rfl
@[simp, grind =] theorem geomSum_one (r : ℕ) : geomSum r 1 = 1 := by simp [geomSum_def]
/-- For $u > 0$, `[u]_r` equals the inclusive sum $1 + r + \cdots + r^{u - 1}$. -/
theorem geomSum_pos_eq (r : ℕ) {u : ℕ} (hu : 0 < u) :
    geomSum r u = ∑ i ∈ Finset.Iic (u - 1), r ^ i := by
  rw [geomSum_def]; congr 1; ext i; simp only [Finset.mem_range, Finset.mem_Iic]; omega
/-- Upper recurrence $[u + 1]_r = [u]_r + r^u$. -/
theorem geomSum_succ (r u : ℕ) : geomSum r (u + 1) = geomSum r u + r ^ u :=
  Finset.sum_range_succ _ _
/-- Lower recurrence $[u]_r \cdot r + 1 = [u + 1]_r$. -/
theorem geomSum_mul_add_one (r u : ℕ) : geomSum r u * r + 1 = geomSum r (u + 1) := by
  induction u with
  | zero => simp
  | succ u ih => rw [geomSum_succ, add_mul, add_right_comm, ih, ← pow_succ, ← geomSum_succ]
/-- Addition law $[u_1 + u_2]_r = [u_1]_r \cdot r^{u_2} + [u_2]_r$. -/
theorem geomSum_add (r u₁ u₂ : ℕ) : geomSum r (u₁ + u₂) = geomSum r u₁ * r ^ u₂ + geomSum r u₂ := by
  induction u₁ with
  | zero => simp
  | succ u₁ ih => rw [Nat.succ_add, geomSum_succ, ih, geomSum_succ, pow_add]; ring
/-- Integer telescoping identity $(r - 1) [u]_r = r^u - 1$ in $\mathbb{Z}$. -/
theorem intCast_sub_one_mul_geomSum (r u : ℕ) :
    ((r : ℤ) - 1) * (geomSum r u : ℤ) = (r : ℤ) ^ u - 1 := by
  rw [geomSum_def, Nat.cast_sum, mul_comm]; simpa only [Nat.cast_pow] using geom_sum_mul (r : ℤ) u

/-- Power law in `ZMGroup m n r`: whenever $r^y \equiv r \pmod m$,
$(b^y a^{x_2})^u = b^{y u} a^{x_2 [u]_r}$ for all $u \in \mathbb{N}$. -/
theorem b_pow_mul_a_pow_pow {m n r y : ℕ} (hry : r ^ y ≡ r [MOD m]) (x₂ u : ℕ) :
    (b m n r ^ y * a m n r ^ x₂) ^ u = b m n r ^ (y * u) * a m n r ^ (x₂ * geomSum r u) := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [pow_succ, ih, b_pow_mul_a_pow_mul, ← Nat.mul_succ]; congr 1; apply a_pow_eq_of_modEq
    have hmod := ((Nat.ModEq.refl (x₂ * geomSum r u)).mul hry).add_right x₂
    rwa [show x₂ * geomSum r u * r + x₂ = x₂ * geomSum r (u + 1) by
      rw [← geomSum_mul_add_one]; ring] at hmod

/-! ### 2. Multiplicative Order Modulo $m$ -/

/-- Multiplicative order $d = o_m(r)$ of $r$ modulo $m$, defined as `orderOf (r : ZMod m)`. -/
@[expose] noncomputable def mulOrderMod (m r : ℕ) : ℕ := orderOf (r : ZMod m)
theorem mulOrderMod_def (m r : ℕ) : mulOrderMod m r = orderOf (r : ZMod m) := rfl
private lemma zmod_pow_eq_one_iff_modEq_one (m r k : ℕ) :
    (r : ZMod m) ^ k = 1 ↔ r ^ k ≡ 1 [MOD m] := by
  rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff]

/-- Divisibility characterization of `mulOrderMod`: $o_m(r) \mid k \iff r^k \equiv 1 \pmod m$. -/
theorem mulOrderMod_dvd_iff_modEq_one {m r k : ℕ} : mulOrderMod m r ∣ k ↔ r ^ k ≡ 1 [MOD m] := by
  rw [mulOrderMod_def, orderOf_dvd_iff_pow_eq_one, zmod_pow_eq_one_iff_modEq_one]
/-- Positivity of $o_m(r)$ when $m > 0$ and $\gcd(r, m) = 1$. -/
theorem mulOrderMod_pos {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) : 0 < mulOrderMod m r := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [mulOrderMod_def, ← ZMod.coe_unitOfCoprime r hcop, orderOf_units]
  exact orderOf_pos (ZMod.unitOfCoprime r hcop)
/-- Least-positive-exponent characterization
$o_m(r) = \min\{k \in \mathbb{N}^* \mid r^k \equiv 1 \pmod m\}$ for $m > 0$ and $\gcd(r, m) = 1$. -/
theorem isLeast_mulOrderMod {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    IsLeast {k : ℕ | 0 < k ∧ r ^ k ≡ 1 [MOD m]} (mulOrderMod m r) :=
  ⟨⟨mulOrderMod_pos hm hcop, mulOrderMod_dvd_iff_modEq_one.mp dvd_rfl⟩,
    fun _ hk ↦ Nat.le_of_dvd hk.1 (mulOrderMod_dvd_iff_modEq_one.mpr hk.2)⟩
/-- If $r^n \equiv 1 \pmod m$ with $n > 0$, then $\gcd(r, m) = 1$. -/
theorem coprime_of_pow_modEq_one {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    r.Coprime m := by
  rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
  have hdvd_rn : r.gcd m ∣ r ^ n := dvd_pow (Nat.gcd_dvd_left r m) hn.ne'
  exact ((hrn.of_dvd (Nat.gcd_dvd_right r m)).dvd_iff dvd_rfl).mp hdvd_rn
/-- Any exponent $n$ satisfying $r^n \equiv 1 \pmod m$ is divisible by $o_m(r)$. -/
theorem mulOrderMod_dvd_of_pow_modEq_one {m n r : ℕ} (hrn : r ^ n ≡ 1 [MOD m]) :
    mulOrderMod m r ∣ n := mulOrderMod_dvd_iff_modEq_one.mpr hrn
/-- Euler's theorem for $o_m(r)$: when $m > 0$ and $\gcd(r, m) = 1$, $o_m(r) \mid \varphi(m)$. -/
theorem mulOrderMod_dvd_totient {m r : ℕ} (hm : 0 < m) (hcop : r.Coprime m) :
    mulOrderMod m r ∣ m.totient := by
  have : NeZero m := ⟨hm.ne'⟩
  rw [mulOrderMod_def, ← ZMod.coe_unitOfCoprime r hcop, orderOf_units,
    ← ZMod.card_units_eq_totient m]
  exact orderOf_dvd_card

/-- Under $\gcd(r, m) = 1$, $r^y \equiv r \pmod m$ holds iff $y \equiv 1 \pmod{o_m(r)}$. -/
theorem pow_modEq_self_iff_modEq_one {m r y : ℕ} (hcop : r.Coprime m) :
    r ^ y ≡ r [MOD m] ↔ y ≡ 1 [MOD mulOrderMod m r] := by
  rcases y with _ | k
  · rw [pow_zero, show (1 ≡ r [MOD m]) ↔ mulOrderMod m r ∣ 1 by
      rw [mulOrderMod_dvd_iff_modEq_one, pow_one, Nat.ModEq.comm]]
    exact ⟨fun hd ↦ by rw [Nat.eq_one_of_dvd_one hd]; exact Nat.modEq_one,
      fun hmod ↦ Nat.modEq_zero_iff_dvd.mp hmod.symm⟩
  · rw [show (r ^ (k + 1) ≡ r [MOD m]) ↔ (r ^ k ≡ 1 [MOD m]) from by
      rw [pow_succ']; exact ⟨fun h ↦ Nat.ModEq.cancel_left_of_coprime hcop.symm (by simpa using h),
        fun h ↦ by simpa using h.mul_left r⟩, ← mulOrderMod_dvd_iff_modEq_one]
    rcases eq_or_ne (mulOrderMod m r) 0 with hd0 | hd0
    · simp [hd0, Nat.ModEq]
    · rw [Nat.modEq_iff_dvd]
      simp only [Nat.cast_add, Nat.cast_one, sub_add_cancel_right, dvd_neg, Int.natCast_dvd_natCast]

/-- If $\gcd(m, r - 1) = 1$ in $\mathbb{Z}$ and $r^u \equiv 1 \pmod m$, then $m \mid [u]_r$. -/
theorem dvd_geomSum_of_pow_modEq_one {m r u : ℕ} (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1))
    (hru : r ^ u ≡ 1 [MOD m]) : m ∣ geomSum r u := by
  rw [← Int.natCast_dvd_natCast]; apply hmr.dvd_of_dvd_mul_left; rw [intCast_sub_one_mul_geomSum]
  exact ((by exact_mod_cast hru : (r ^ u : ℤ) ≡ (1 : ℤ) [ZMOD (m : ℤ)])).symm.dvd

/-- For every $s \in \mathbb{N}$, if $\gcd(m, r - 1) = 1$ in $\mathbb{Z}$, then
$m \mid [o_m(r) \cdot s]_r$. -/
theorem dvd_geomSum_mul_of_mulOrderMod_dvd {m r : ℕ} (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1))
    (s : ℕ) : m ∣ geomSum r (mulOrderMod m r * s) :=
  dvd_geomSum_of_pow_modEq_one hmr (mulOrderMod_dvd_iff_modEq_one.mp (dvd_mul_right _ s))

/-! ### 3. Semidirect Product Isomorphism and Normal Form -/

/-- Unit $u_r \in (\mathbb{Z}/m\mathbb{Z})^\times$ lifting $r \bmod m$ when $n > 0$ and
$r^n \equiv 1 \pmod m$. -/
@[expose] def conjUnit (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) : (ZMod m)ˣ :=
  ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn)
theorem conjUnit_def (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    conjUnit m n r hn hrn = ZMod.unitOfCoprime r (coprime_of_pow_modEq_one hn hrn) := rfl
@[simp, grind =] theorem val_conjUnit (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    ((conjUnit m n r hn hrn : (ZMod m)ˣ) : ZMod m) = (r : ZMod m) := ZMod.coe_unitOfCoprime r _
@[simp, grind =] theorem conjUnit_pow_n (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    conjUnit m n r hn hrn ^ n = 1 := by
  ext; rw [Units.val_pow_eq_pow_val, val_conjUnit, Units.val_one]
  exact (zmod_pow_eq_one_iff_modEq_one m r n).mpr hrn
/-- Inverse of `ZMGroup.conjUnit` has `n`-th power equal to `1`. -/
@[grind =] theorem inv_conjUnit_pow_n (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    (conjUnit m n r hn hrn)⁻¹ ^ n = 1 := by rw [inv_pow, conjUnit_pow_n, inv_one]

private def zmodLiftHom {G : Type*} [Group G] (k : ℕ) (g : G) (hg : g ^ k = 1) :
    Multiplicative (ZMod k) →* G :=
  (ZMod.lift k ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
    rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]⟩).toMultiplicativeLeft
private lemma zmodLiftHom_ofAdd_intCast {G : Type*} [Group G] (k : ℕ) (g : G) (hg : g ^ k = 1)
    (z : ℤ) : zmodLiftHom k g hg (Multiplicative.ofAdd (z : ZMod k)) = g ^ z := by
  let p : {f : ℤ →+ Additive G // f (k : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      rw [zmultiplesHom_apply, natCast_zsmul, ← ofMul_pow, hg, ofMul_one]⟩
  simpa only [zmodLiftHom, p, AddMonoidHom.coe_toMultiplicativeLeft, Function.comp_apply,
    toAdd_ofAdd, zmultiplesHom_apply, toMul_zsmul, toMul_ofMul] using
    congrArg Additive.toMul (ZMod.lift_coe k p z)
private lemma zmodLiftHom_ofAdd_one {G : Type*} [Group G] (k : ℕ) (g : G) (hg : g ^ k = 1) :
    zmodLiftHom k g hg (Multiplicative.ofAdd 1) = g := by
  have h := zmodLiftHom_ofAdd_intCast k g hg 1; rwa [Int.cast_one, zpow_one] at h
private lemma zmod_multiplicative_hom_ext {k : ℕ} {G : Type*} [Group G]
    {f₁ f₂ : Multiplicative (ZMod k) →* G}
    (h1 : f₁ (Multiplicative.ofAdd 1) = f₂ (Multiplicative.ofAdd 1)) : f₁ = f₂ := by
  apply DFunLike.ext; intro x; obtain ⟨z, hz⟩ := ZMod.intCast_surjective (Multiplicative.toAdd x)
  rw [show x = (Multiplicative.ofAdd (1 : ZMod k)) ^ z from
    Multiplicative.toAdd.injective (by rw [toAdd_zpow, toAdd_ofAdd, zsmul_one, hz]),
    map_zpow, map_zpow, h1]

private def rightZModHom (m n r : ℕ) : ZMGroup m n r →* Multiplicative (ZMod n) :=
  lift m n r 1 (Multiplicative.ofAdd 1) (one_pow m)
    (by rw [← ofAdd_nsmul, nsmul_one, ZMod.natCast_self, ofAdd_zero]) (by group)
private def inrZModHom (m n r : ℕ) : Multiplicative (ZMod n) →* ZMGroup m n r :=
  zmodLiftHom n (b m n r) (b_pow_n m n r)
private def inlZModHom (m n r : ℕ) : Multiplicative (ZMod m) →* ZMGroup m n r :=
  zmodLiftHom m (a m n r) (a_pow_m m n r)
private lemma rightInverse_inrZModHom (m n r : ℕ) :
    Function.RightInverse (inrZModHom m n r) (rightZModHom m n r) := fun j ↦
  DFunLike.congr_fun
    (zmod_multiplicative_hom_ext (f₁ := (rightZModHom m n r).comp (inrZModHom m n r))
      (f₂ := MonoidHom.id _)
      (by rw [MonoidHom.comp_apply, inrZModHom, zmodLiftHom_ofAdd_one, rightZModHom, lift_b]; rfl))
    j

private def toSplitMetacyclicHom (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    ZMGroup m n r →*
      SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn) :=
  let u := conjUnit m n r hn hrn; let hu := inv_conjUnit_pow_n m n r hn hrn
  lift m n r (SplitMetacyclicGroup.a m n u⁻¹ hu) (SplitMetacyclicGroup.s m n u⁻¹ hu)
    (by rw [SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
          ofAdd_zero, map_one])
    (by rw [SplitMetacyclicGroup.s_def, ← map_pow, ← ofAdd_nsmul, nsmul_one, ZMod.natCast_self,
          ofAdd_zero, map_one])
    (by
      have hconj := SplitMetacyclicGroup.conj_s_inl m n u⁻¹ hu (u : ZMod m)
      rw [Units.inv_mul] at hconj
      have hmul : (SplitMetacyclicGroup.s m n u⁻¹ hu)⁻¹ * SplitMetacyclicGroup.a m n u⁻¹ hu *
          SplitMetacyclicGroup.s m n u⁻¹ hu =
          SemidirectProduct.inl (Multiplicative.ofAdd (u : ZMod m)) := by
        rw [SplitMetacyclicGroup.a_def, ← hconj]; group
      rw [hmul, SplitMetacyclicGroup.a_def, ← map_pow, ← ofAdd_nsmul, nsmul_one, val_conjUnit])

private lemma b_mul_a_mul_b_inv {m n r : ℕ} (hn : 0 < n) :
    b m n r * a m n r * (b m n r)⁻¹ = a m n r ^ (r ^ (n - 1)) := by
  have hbn : b m n r * b m n r ^ (n - 1) = 1 := by
    rw [← pow_succ', Nat.sub_add_cancel hn, b_pow_n]
  have h := b_pow_inv_mul_a_mul_b_pow m n r (n - 1)
  rwa [eq_inv_of_mul_eq_one_right hbn, inv_inv] at h

private def fromSplitMetacyclicHom (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn) →*
      ZMGroup m n r := by
  have : NeZero n := ⟨hn.ne'⟩
  let u := conjUnit m n r hn hrn; let hu := inv_conjUnit_pow_n m n r hn hrn
  refine SemidirectProduct.lift (inlZModHom m n r) (inrZModHom m n r) (fun y ↦ ?_)
  have h1 : (MulAut.conj (inrZModHom m n r (Multiplicative.ofAdd 1))).toMonoidHom.comp
      (inlZModHom m n r) = (inlZModHom m n r).comp
        (SplitMetacyclicGroup.action m n u⁻¹ hu (Multiplicative.ofAdd 1)).toMonoidHom := by
    apply zmod_multiplicative_hom_ext
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, inrZModHom, inlZModHom,
      zmodLiftHom_ofAdd_one, MulAut.conj_apply, SplitMetacyclicGroup.action_ofAdd_one, mul_one]
    have hu_inv : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = (((r ^ (n - 1) : ℕ) : ℤ) : ZMod m) := by
      rw [Int.cast_natCast]; apply (Units.mul_right_inj u).mp
      rw [Units.mul_inv, val_conjUnit, Nat.cast_pow, ← pow_succ', Nat.sub_add_cancel hn]
      exact ((zmod_pow_eq_one_iff_modEq_one m r n).mpr hrn).symm
    rw [hu_inv, zmodLiftHom_ofAdd_intCast, zpow_natCast, b_mul_a_mul_b_inv hn]
  have hstep : ∀ k : ℕ, ∀ x,
      MulAut.conj (inrZModHom m n r (Multiplicative.ofAdd 1 ^ k)) (inlZModHom m n r x) =
        inlZModHom m n r (SplitMetacyclicGroup.action m n u⁻¹ hu (Multiplicative.ofAdd 1 ^ k) x) :=
    fun k ↦ by
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x; rw [pow_succ', map_mul, map_mul, map_mul, MulAut.mul_apply, MulAut.mul_apply, ih x]
        exact DFunLike.congr_fun h1 _
  have hy : y = Multiplicative.ofAdd 1 ^ (Multiplicative.toAdd y).val :=
    Multiplicative.toAdd.injective (by simp)
  apply DFunLike.ext; intro x; rw [hy]; exact (hstep _ x).symm

/-- Explicit group isomorphism identifying `ZMGroup m n r` with
`SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹ _` when $n > 0$ and $r^n \equiv 1 \pmod m$. -/
def equivSplitMetacyclic (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    ZMGroup m n r ≃*
      SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn) :=
  MonoidHom.toMulEquiv (toSplitMetacyclicHom m n r hn hrn) (fromSplitMetacyclicHom m n r hn hrn)
    (hom_ext (by simp [toSplitMetacyclicHom, fromSplitMetacyclicHom, SplitMetacyclicGroup.a_def,
                   inlZModHom, zmodLiftHom_ofAdd_one])
      (by simp [toSplitMetacyclicHom, fromSplitMetacyclicHom, SplitMetacyclicGroup.s_def,
            inrZModHom, zmodLiftHom_ofAdd_one]))
    (by
      let F := (toSplitMetacyclicHom m n r hn hrn).comp (fromSplitMetacyclicHom m n r hn hrn)
      have hinl : F.comp SemidirectProduct.inl = SemidirectProduct.inl :=
        zmod_multiplicative_hom_ext (by simp [F, toSplitMetacyclicHom, fromSplitMetacyclicHom,
          SplitMetacyclicGroup.a_def, inlZModHom, zmodLiftHom_ofAdd_one])
      have hinr : F.comp SemidirectProduct.inr = SemidirectProduct.inr :=
        zmod_multiplicative_hom_ext (by simp [F, toSplitMetacyclicHom, fromSplitMetacyclicHom,
          SplitMetacyclicGroup.s_def, inrZModHom, zmodLiftHom_ofAdd_one])
      apply DFunLike.ext; intro g; rw [← SemidirectProduct.inl_left_mul_inr_right g, map_mul]
      exact congrArg₂ (· * ·) (DFunLike.congr_fun hinl g.left) (DFunLike.congr_fun hinr g.right))

@[simp, grind =] theorem equivSplitMetacyclic_a (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    equivSplitMetacyclic m n r hn hrn (a m n r) =
      SplitMetacyclicGroup.a m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn) := by
  simp [equivSplitMetacyclic, toSplitMetacyclicHom]
@[simp, grind =] theorem equivSplitMetacyclic_b (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    equivSplitMetacyclic m n r hn hrn (b m n r) =
      SplitMetacyclicGroup.s m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn) := by
  simp [equivSplitMetacyclic, toSplitMetacyclicHom]
@[simp, grind =] theorem equivSplitMetacyclic_symm_a (m n r : ℕ) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) :
    (equivSplitMetacyclic m n r hn hrn).symm
        (SplitMetacyclicGroup.a m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn)) =
      a m n r :=
  (equivSplitMetacyclic m n r hn hrn).symm_apply_eq.mpr (equivSplitMetacyclic_a m n r hn hrn).symm
@[simp, grind =] theorem equivSplitMetacyclic_symm_s (m n r : ℕ) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) :
    (equivSplitMetacyclic m n r hn hrn).symm
        (SplitMetacyclicGroup.s m n (conjUnit m n r hn hrn)⁻¹ (inv_conjUnit_pow_n m n r hn hrn)) =
      b m n r :=
  (equivSplitMetacyclic m n r hn hrn).symm_apply_eq.mpr (equivSplitMetacyclic_b m n r hn hrn).symm

/-- Cardinality formula $|\mathrm{ZM}(m, n, r)| = m n$ under $n > 0$ and $r^n \equiv 1 \pmod m$. -/
theorem natCard (m n r : ℕ) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card (ZMGroup m n r) = m * n := by
  rw [Nat.card_congr (equivSplitMetacyclic m n r hn hrn).toEquiv, SplitMetacyclicGroup.nat_card]

/-- Finiteness of `ZMGroup m n r` when $m > 0$, $n > 0$, and $r^n \equiv 1 \pmod m$. -/
theorem finite {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Finite (ZMGroup m n r) :=
  Nat.finite_of_card_ne_zero (by rw [natCard m n r hn hrn]; exact (Nat.mul_pos hm hn).ne')

/-- Normal-form equality criterion: under $n > 0$ and $r^n \equiv 1 \pmod m$,
$b^{u_1} a^{v_1} = b^{u_2} a^{v_2} \iff u_1 \equiv u_2 \pmod n \land v_1 \equiv v_2 \pmod m$. -/
theorem b_pow_mul_a_pow_eq_iff {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m])
    {u₁ v₁ u₂ v₂ : ℕ} :
    b m n r ^ u₁ * a m n r ^ v₁ = b m n r ^ u₂ * a m n r ^ v₂ ↔
      u₁ ≡ u₂ [MOD n] ∧ v₁ ≡ v₂ [MOD m] := by
  refine ⟨fun h ↦ ?_, fun ⟨hu, hv⟩ ↦ by rw [b_pow_eq_of_modEq hu, a_pow_eq_of_modEq hv]⟩
  have hr_eq := congrArg (rightZModHom m n r) h
  simp only [rightZModHom, map_mul, map_pow, lift_a, lift_b, one_pow, mul_one,
    ← ofAdd_nsmul, nsmul_one] at hr_eq
  have hu : u₁ ≡ u₂ [MOD n] :=
    (ZMod.natCast_eq_natCast_iff u₁ u₂ n).mp (Multiplicative.ofAdd.injective hr_eq)
  rw [b_pow_eq_of_modEq hu] at h
  let e := equivSplitMetacyclic m n r hn hrn
  have hl_eq : (e (a m n r ^ v₁)).left = (e (a m n r ^ v₂)).left :=
    congrArg SemidirectProduct.left (congrArg e (mul_left_cancel h))
  simp only [e, map_pow, equivSplitMetacyclic_a, SplitMetacyclicGroup.a_def,
    ← SemidirectProduct.inl.map_pow, SemidirectProduct.left_inl, ← ofAdd_nsmul, nsmul_one] at hl_eq
  exact ⟨hu, (ZMod.natCast_eq_natCast_iff v₁ v₂ m).mp (Multiplicative.ofAdd.injective hl_eq)⟩

/-- Unique normal-form decomposition in `ZMGroup m n r`: for $m > 0$, $n > 0$, and
$r^n \equiv 1 \pmod m$, every $g \in \mathrm{ZM}(m, n, r)$ has a unique pair $(u, v)$ with
$u < n$, $v < m$, and $g = b^u a^v$. -/
theorem existsUnique_b_pow_mul_a_pow {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) (g : ZMGroup m n r) :
    ∃! p : ℕ × ℕ, p.1 < n ∧ p.2 < m ∧ g = b m n r ^ p.1 * a m n r ^ p.2 := by
  have : NeZero m := ⟨hm.ne'⟩; have : NeZero n := ⟨hn.ne'⟩
  let e := equivSplitMetacyclic m n r hn hrn
  let u : ℕ := (Multiplicative.toAdd (e g).right).val
  have hu_lt : u < n := (Multiplicative.toAdd (e g).right).val_lt
  let y := e ((b m n r ^ u)⁻¹ * g)
  have hy_right : y.right = 1 := by
    change SemidirectProduct.rightHom (e ((b m n r ^ u)⁻¹ * g)) = 1
    simp only [e, map_mul, map_inv, map_pow, equivSplitMetacyclic_b, SplitMetacyclicGroup.s_def,
      SemidirectProduct.rightHom_inr, ← ofAdd_nsmul, nsmul_one, u, ZMod.natCast_zmod_val,
      ofAdd_toAdd]
    exact inv_mul_cancel (e g).right
  let v : ℕ := (Multiplicative.toAdd y.left).val
  have hv_lt : v < m := (Multiplicative.toAdd y.left).val_lt
  have hy_inl : y = SemidirectProduct.inl (Multiplicative.ofAdd (v : ZMod m)) :=
    SemidirectProduct.ext (by simp [v]) hy_right
  have hgv : (b m n r ^ u)⁻¹ * g = a m n r ^ v := by
    have h2 : e.symm (SemidirectProduct.inl (Multiplicative.ofAdd (v : ZMod m))) = a m n r ^ v := by
      simpa [e, equivSplitMetacyclic, fromSplitMetacyclicHom, inlZModHom] using
        zmodLiftHom_ofAdd_intCast m (a m n r) (a_pow_m m n r) v
    simpa [y, h2] using congrArg e.symm hy_inl
  refine ⟨(u, v), ⟨hu_lt, hv_lt, eq_mul_of_inv_mul_eq hgv⟩, fun ⟨u', v'⟩ ⟨hu', hv', hguv⟩ ↦ ?_⟩
  obtain ⟨hmu, hmv⟩ := (b_pow_mul_a_pow_eq_iff hn hrn).mp
    (hguv.symm.trans (eq_mul_of_inv_mul_eq hgv))
  exact Prod.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hu', Nat.mod_eq_of_lt hu_lt] using hmu)
    (by simpa [Nat.ModEq, Nat.mod_eq_of_lt hv', Nat.mod_eq_of_lt hv_lt] using hmv)

/-- Under $m > 0$, $n > 0$, and $r^n \equiv 1 \pmod m$, the generator $a$ has exact order $m$. -/
theorem orderOf_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    orderOf (a m n r) = m := by
  refine (orderOf_eq_iff hm).mpr ⟨a_pow_m m n r, fun k hk_lt hk_pos hk_eq ↦ ?_⟩
  have h1 : b m n r ^ 0 * a m n r ^ k = b m n r ^ 0 * a m n r ^ 0 := by simpa using hk_eq
  have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn).mp h1).2
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt, Nat.zero_mod] at hmod; exact hk_pos.ne' hmod

/-- Under $n > 0$ and $r^n \equiv 1 \pmod m$, the generator $b$ has exact order $n$. -/
theorem orderOf_b {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) : orderOf (b m n r) = n := by
  refine (orderOf_eq_iff hn).mpr ⟨b_pow_n m n r, fun k hk_lt hk_pos hk_eq ↦ ?_⟩
  have h1 : b m n r ^ k * a m n r ^ 0 = b m n r ^ 0 * a m n r ^ 0 := by simpa using hk_eq
  have hmod := ((b_pow_mul_a_pow_eq_iff hn hrn).mp h1).1
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk_lt, Nat.zero_mod] at hmod; exact hk_pos.ne' hmod

/-- Under $n > 0$ and $r^n \equiv 1 \pmod m$, $\langle a \rangle \cap \langle b \rangle = 1$. -/
theorem zpowers_a_inf_zpowers_b {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Subgroup.zpowers (a m n r) ⊓ Subgroup.zpowers (b m n r) = ⊥ := by
  rw [eq_bot_iff]; rintro g ⟨hga, hgb⟩; rw [Subgroup.mem_bot]
  obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp hga
  obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp hgb
  apply (equivSplitMetacyclic m n r hn hrn).injective; rw [map_one]
  refine SemidirectProduct.ext ?_ ?_
  · rw [← hkb, map_zpow, equivSplitMetacyclic_b, SplitMetacyclicGroup.s_def,
      ← SemidirectProduct.inr.map_zpow, SemidirectProduct.left_inr, SemidirectProduct.one_left]
  · rw [map_zpow, equivSplitMetacyclic_a, SplitMetacyclicGroup.a_def,
      ← SemidirectProduct.inl.map_zpow, SemidirectProduct.right_inl, SemidirectProduct.one_right]

/-- Under $m > 0$, $n > 0$, and $r^n \equiv 1 \pmod m$, $|\langle a \rangle| = m$. -/
theorem natCard_zpowers_a {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(Subgroup.zpowers (a m n r)) = m := by rw [Nat.card_zpowers, orderOf_a hm hn hrn]

/-- Under $n > 0$ and $r^n \equiv 1 \pmod m$, $|\langle b \rangle| = n$. -/
theorem natCard_zpowers_b {m n r : ℕ} (hn : 0 < n) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(Subgroup.zpowers (b m n r)) = n := by rw [Nat.card_zpowers, orderOf_b hn hrn]

/-- Whenever $n > 0$, the cyclic subgroup $\langle a \rangle$ is normal in `ZMGroup m n r`. -/
theorem normal_zpowers_a {m n r : ℕ} (hn : 0 < n) : (Subgroup.zpowers (a m n r)).Normal := by
  let N := Subgroup.zpowers (a m n r)
  let M : Subgroup (ZMGroup m n r) :=
    { carrier := {g | (∀ x ∈ N, g * x * g⁻¹ ∈ N) ∧ (∀ x ∈ N, g⁻¹ * x * g ∈ N)}
      one_mem' := ⟨by simp, by simp⟩
      mul_mem' := fun hg₁ hg₂ ↦ ⟨fun x hx ↦ by simpa [mul_assoc] using hg₁.1 _ (hg₂.1 x hx),
        fun x hx ↦ by simpa [mul_assoc] using hg₂.2 _ (hg₁.2 x hx)⟩
      inv_mem' := fun hg ↦ ⟨fun x hx ↦ by rw [inv_inv]; exact hg.2 x hx,
        fun x hx ↦ by rw [inv_inv]; exact hg.1 x hx⟩ }
  have ha : a m n r ∈ N := Subgroup.mem_zpowers _
  have haM : a m n r ∈ M := ⟨fun _ hx ↦ N.mul_mem (N.mul_mem ha hx) (N.inv_mem ha),
    fun _ hx ↦ N.mul_mem (N.mul_mem (N.inv_mem ha) hx) ha⟩
  have hbM : b m n r ∈ M := by
    refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;> obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    · have hconj := map_zpow (MulAut.conj (b m n r)) (a m n r) k
      simp only [MulAut.conj_apply] at hconj; rw [hconj, b_mul_a_mul_b_inv hn]
      exact N.zpow_mem (N.pow_mem ha _) k
    · have hconj := map_zpow (MulAut.conj (b m n r)⁻¹) (a m n r) k
      simp only [MulAut.conj_apply, inv_inv] at hconj; rw [hconj, b_inv_mul_a_mul_b]
      exact N.zpow_mem (N.pow_mem ha _) k
  have htop : (⊤ : Subgroup (ZMGroup m n r)) ≤ M := by
    rw [← closure_a_b, Subgroup.closure_le]; rintro x (rfl | rfl); exacts [haM, hbM]
  exact ⟨fun x hx g ↦ (htop (Subgroup.mem_top g)).1 x hx⟩

/-- Typeclass instance witnessing normality of $\langle a \rangle$ when `[NeZero n]` is in scope. -/
instance instNormalZPowersA (m n r : ℕ) [NeZero n] : (Subgroup.zpowers (a m n r)).Normal :=
  normal_zpowers_a (NeZero.pos n)

private lemma ker_rightZModHom (m n r : ℕ) [(Subgroup.zpowers (a m n r)).Normal] :
    (rightZModHom m n r).ker = Subgroup.zpowers (a m n r) := by
  let N := Subgroup.zpowers (a m n r)
  refine le_antisymm (fun g hg ↦ ?_)
    (Subgroup.zpowers_le.mpr (by simp [rightZModHom, MonoidHom.mem_ker]))
  let qb : ZMGroup m n r ⧸ N := QuotientGroup.mk (b m n r)
  have hqbn : qb ^ n = 1 := by
    change QuotientGroup.mk (b m n r ^ n) = 1; rw [b_pow_n, QuotientGroup.mk_one]
  have hcomp : (zmodLiftHom n qb hqbn).comp (rightZModHom m n r) = QuotientGroup.mk' N :=
    hom_ext (by
        rw [MonoidHom.comp_apply, rightZModHom, lift_a, map_one, QuotientGroup.mk'_apply]
        exact ((QuotientGroup.eq_one_iff (a m n r)).mpr (Subgroup.mem_zpowers _)).symm)
      (by rw [MonoidHom.comp_apply, rightZModHom, lift_b, zmodLiftHom_ofAdd_one,
            QuotientGroup.mk'_apply])
  have hmk : QuotientGroup.mk' N g = 1 := by
    rw [← hcomp, MonoidHom.comp_apply, MonoidHom.mem_ker.mp hg, map_one]
  exact (QuotientGroup.eq_one_iff g).mp hmk

/-- Quotient isomorphism identifying `ZMGroup m n r ⧸ Subgroup.zpowers (a m n r)` with
`Multiplicative (ZMod n)`, sending $\overline{b}$ to $1 \bmod n$ and $\overline{a}$ to $1$. -/
def quotientZPowersAMulEquiv (m n r : ℕ) [(Subgroup.zpowers (a m n r)).Normal] :
    ZMGroup m n r ⧸ Subgroup.zpowers (a m n r) ≃* Multiplicative (ZMod n) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_rightZModHom m n r).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (rightZModHom m n r)
      (inrZModHom m n r) (rightInverse_inrZModHom m n r))

@[simp, grind =] theorem quotientZPowersAMulEquiv_mk_a (m n r : ℕ)
    [(Subgroup.zpowers (a m n r)).Normal] :
    quotientZPowersAMulEquiv m n r (QuotientGroup.mk (a m n r)) = 1 := by
  change rightZModHom m n r (a m n r) = 1; simp [rightZModHom]
@[simp, grind =] theorem quotientZPowersAMulEquiv_mk_b (m n r : ℕ)
    [(Subgroup.zpowers (a m n r)).Normal] :
    quotientZPowersAMulEquiv m n r (QuotientGroup.mk (b m n r)) = Multiplicative.ofAdd 1 := by
  change rightZModHom m n r (b m n r) = Multiplicative.ofAdd 1; simp [rightZModHom]
@[simp, grind =] theorem quotientZPowersAMulEquiv_symm_ofAdd_one (m n r : ℕ)
    [(Subgroup.zpowers (a m n r)).Normal] :
    (quotientZPowersAMulEquiv m n r).symm (.ofAdd 1) = QuotientGroup.mk (b m n r) := by
  apply (quotientZPowersAMulEquiv m n r).injective; simp

/-! ### 4. ZM-Group Invariants, Huppert's Theorem, and Characteristicity -/

/-- Every `ZMGroup m n r` with $m > 0$, $n > 0$, $\gcd(m, n) = 1$, and $r^n \equiv 1 \pmod m$ is a
Z-group. -/
theorem isZGroup {m n r : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m.Coprime n)
    (hrn : r ^ n ≡ 1 [MOD m]) : IsZGroup (ZMGroup m n r) := by
  have : NeZero m := ⟨hm.ne'⟩
  have hcop : (Nat.card (Multiplicative (ZMod m))).Coprime (Nat.card (Multiplicative (ZMod n))) :=
    by simpa [Nat.card_congr Multiplicative.toAdd] using hmn
  have hSM : IsZGroup (SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹
      (inv_conjUnit_pow_n m n r hn hrn)) :=
    isZGroup_of_coprime (f := SemidirectProduct.inl) (f' := SemidirectProduct.rightHom)
      SemidirectProduct.range_inl_eq_ker_rightHom.ge hcop
  exact IsZGroup.of_injective (f := (equivSplitMetacyclic m n r hn hrn).toMonoidHom)
    (equivSplitMetacyclic m n r hn hrn).injective

private lemma isCoprime_iff_commutator_splitMetacyclic {m n r : ℕ} (hn : 0 < n)
    (hrn : r ^ n ≡ 1 [MOD m]) :
    IsCoprime (m : ℤ) ((r : ℤ) - 1) ↔
      commutator (SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹
        (inv_conjUnit_pow_n m n r hn hrn)) =
      Subgroup.zpowers (SplitMetacyclicGroup.a m n (conjUnit m n r hn hrn)⁻¹
        (inv_conjUnit_pow_n m n r hn hrn)) := by
  let u := conjUnit m n r hn hrn; let hu := inv_conjUnit_pow_n m n r hn hrn
  rw [SplitMetacyclicGroup.commutator_eq_zpowers, SplitMetacyclicGroup.a_def]
  have hmul_u : ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) = 1 := Units.inv_mul u
  have hmul_u' : (u : ZMod m) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := Units.mul_inv u
  constructor
  · rintro ⟨ca, cb, hbez⟩
    have hrmod1 : (cb : ZMod m) * ((u : ZMod m) - 1) = 1 := by
      rw [show (u : ZMod m) = (r : ZMod m) from val_conjUnit m n r hn hrn]
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sub, Int.cast_one,
        ZMod.natCast_self, mul_zero, zero_add] using congrArg (Int.cast (R := ZMod m)) hbez
    have huinv_unit : (((u⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * (-(u : ZMod m) * (cb : ZMod m)) = 1 := by
      linear_combination hrmod1 - (cb : ZMod m) * hmul_u
    refine le_antisymm ?_ ?_ <;>
      rw [Subgroup.zpowers_le, SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff]
    · exact ⟨((u⁻¹ : (ZMod m)ˣ) : ZMod m) - 1, by rw [one_mul]⟩
    · exact ⟨-(u : ZMod m) * (cb : ZMod m), by rw [huinv_unit]⟩
  · intro heq
    have hinl : SemidirectProduct.inl (φ := SplitMetacyclicGroup.action m n u⁻¹ hu)
        (Multiplicative.ofAdd (1 : ZMod m)) ∈ Subgroup.zpowers
          (SemidirectProduct.inl (Multiplicative.ofAdd (((u⁻¹ : (ZMod m)ˣ) : ZMod m) - 1))) := by
      rw [heq]; exact Subgroup.mem_zpowers _
    obtain ⟨i, hi⟩ := (SplitMetacyclicGroup.mem_zpowers_inl_ofAdd_iff _ _).mp hinl
    have hi_eq : (((u⁻¹ : (ZMod m)ˣ) : ZMod m) - 1) * i = 1 :=
      Multiplicative.ofAdd.injective (SemidirectProduct.inl_injective hi).symm
    let j : ZMod m := -((u⁻¹ : (ZMod m)ˣ) : ZMod m) * i
    have hj_eq : ((r : ZMod m) - 1) * j = 1 := by
      rw [show (r : ZMod m) = (u : ZMod m) from (val_conjUnit m n r hn hrn).symm]
      linear_combination hi_eq - i * hmul_u'
    let b_int : ℤ := ZMod.cast j
    obtain ⟨a_int, ha_int⟩ : (m : ℤ) ∣ 1 - ((r : ℤ) - 1) * b_int := by
      rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; simpa [b_int] using hj_eq
    exact ⟨a_int, b_int, by linear_combination -ha_int⟩

/-- Derived subgroup formula $\mathrm{ZM}(m, n, r)' = \langle a \rangle$ under $n > 0$,
$\gcd(m, r - 1) = 1$, and $r^n \equiv 1 \pmod m$. -/
theorem commutator_eq_zpowers_a {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    commutator (ZMGroup m n r) = Subgroup.zpowers (a m n r) := by
  let e := equivSplitMetacyclic m n r hn hrn
  apply Subgroup.map_injective (f := e.toMonoidHom) e.injective
  have hrange : e.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr e.surjective
  have h1 : Subgroup.map e.toMonoidHom (commutator (ZMGroup m n r)) =
      commutator (SplitMetacyclicGroup m n (conjUnit m n r hn hrn)⁻¹
        (inv_conjUnit_pow_n m n r hn hrn)) := by
    rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, hrange, ← commutator_def]
  rw [h1, (isCoprime_iff_commutator_splitMetacyclic hn hrn).mp hmr, MonoidHom.map_zpowers,
    MulEquiv.coe_toMonoidHom]
  exact congrArg Subgroup.zpowers (equivSplitMetacyclic_a m n r hn hrn).symm

/-- Cardinality of the derived subgroup $|\mathrm{ZM}(m, n, r)'| = m$. -/
theorem natCard_commutator {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(commutator (ZMGroup m n r)) = m := by
  rw [commutator_eq_zpowers_a hn hmr hrn, natCard_zpowers_a hm hn hrn]

private lemma ker_rightZModHom_eq_commutator {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    (rightZModHom m n r).ker = commutator (ZMGroup m n r) := by
  have : (Subgroup.zpowers (a m n r)).Normal := normal_zpowers_a hn
  rw [ker_rightZModHom m n r, commutator_eq_zpowers_a hn hmr hrn]

/-- Abelianization isomorphism $\mathrm{ZM}(m, n, r)^{\mathrm{ab}} \simeq* \mathrm{Multiplicative}
(\mathbb{Z}/n\mathbb{Z})$ sending $\overline{b}$ to $1 \bmod n$ and $\overline{a}$ to $1$. -/
def abelianizationMulEquiv {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Group.Abelianization (ZMGroup m n r) ≃* Multiplicative (ZMod n) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_rightZModHom_eq_commutator hn hmr hrn).symm).trans
    (QuotientGroup.quotientKerEquivOfRightInverse (rightZModHom m n r)
      (inrZModHom m n r) (rightInverse_inrZModHom m n r))

@[simp, grind =] theorem abelianizationMulEquiv_of_a {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    abelianizationMulEquiv hn hmr hrn (Group.Abelianization.of (a m n r)) = 1 := by
  change rightZModHom m n r (a m n r) = 1; simp [rightZModHom]
@[simp, grind =] theorem abelianizationMulEquiv_of_b {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    abelianizationMulEquiv hn hmr hrn (Group.Abelianization.of (b m n r)) = Multiplicative.ofAdd
      1 := by
  change rightZModHom m n r (b m n r) = Multiplicative.ofAdd 1; simp [rightZModHom]
@[simp, grind =] theorem abelianizationMulEquiv_symm_ofAdd_one {m n r : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    (abelianizationMulEquiv hn hmr hrn).symm (Multiplicative.ofAdd 1) =
      Group.Abelianization.of (b m n r) := by
  apply (abelianizationMulEquiv hn hmr hrn).injective; simp

/-- Center membership criterion on normal-form words: under $n > 0$, $\gcd(m, r - 1) = 1$,
$r^n \equiv 1 \pmod m$, and $v < m$, $b^u a^v \in Z(\mathrm{ZM}(m, n, r))$ iff $o_m(r) \mid u$
and $v = 0$. -/
theorem mem_center_b_pow_mul_a_pow_iff {m n r u v : ℕ} (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) (hv : v < m) :
    b m n r ^ u * a m n r ^ v ∈ Subgroup.center (ZMGroup m n r) ↔
      mulOrderMod m r ∣ u ∧ v = 0 := by
  have hcent : ∀ g : ZMGroup m n r, g ∈ Subgroup.center (ZMGroup m n r) ↔
      g * a m n r = a m n r * g ∧ g * b m n r = b m n r * g := fun g ↦ by
    have hcl : Subgroup.center (ZMGroup m n r) =
        Subgroup.centralizer ({a m n r, b m n r} : Set (ZMGroup m n r)) := by
      rw [← Subgroup.centralizer_closure, closure_a_b]
      ext x; simp [Subgroup.mem_center_iff, Subgroup.mem_centralizer_iff]
    rw [hcl, Subgroup.mem_centralizer_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩, fun ⟨ha, hb⟩ ↦ ⟨ha.symm, hb.symm⟩⟩
  have hcomm_a : (b m n r ^ u * a m n r ^ v) * a m n r = a m n r * (b m n r ^ u * a m n r ^ v) ↔
      mulOrderMod m r ∣ u := by
    have hlhs : (b m n r ^ u * a m n r ^ v) * a m n r = b m n r ^ u * a m n r ^ (v + 1) := by
      rw [mul_assoc, ← pow_succ]
    have hrhs : a m n r * (b m n r ^ u * a m n r ^ v) = b m n r ^ u * a m n r ^ (r ^ u + v) := by
      simpa using b_pow_mul_a_pow_mul m n r 0 1 u v
    have hcancel : (1 + v ≡ r ^ u + v [MOD m]) ↔ (r ^ u ≡ 1 [MOD m]) :=
      ⟨fun h ↦ (Nat.ModEq.add_right_cancel' v h).symm, fun h ↦ h.symm.add_right v⟩
    rw [hlhs, hrhs, b_pow_mul_a_pow_eq_iff hn hrn, and_iff_right (Nat.ModEq.refl u),
      add_comm v 1, hcancel, ← mulOrderMod_dvd_iff_modEq_one]
  have hcomm_b : (b m n r ^ u * a m n r ^ v) * b m n r = b m n r * (b m n r ^ u * a m n r ^ v) ↔
      v = 0 := by
    have hlhs : (b m n r ^ u * a m n r ^ v) * b m n r = b m n r ^ (u + 1) * a m n r ^ (v * r) := by
      simpa using b_pow_mul_a_pow_mul m n r u v 1 0
    have hrhs : b m n r * (b m n r ^ u * a m n r ^ v) = b m n r ^ (u + 1) * a m n r ^ v := by
      rw [← mul_assoc, ← pow_succ']
    rw [hlhs, hrhs, b_pow_mul_a_pow_eq_iff hn hrn, and_iff_right (Nat.ModEq.refl (u + 1))]
    refine ⟨fun hmod ↦ ?_, fun h0 ↦ by simp [h0, Nat.ModEq]⟩
    have hdvd_int : (m : ℤ) ∣ (v : ℤ) * ((r : ℤ) - 1) := by
      have hz : ((v * r : ℕ) : ℤ) ≡ (v : ℤ) [ZMOD (m : ℤ)] := by exact_mod_cast hmod
      rw [show (v : ℤ) * ((r : ℤ) - 1) = ((v * r : ℕ) : ℤ) - (v : ℤ) by push_cast; ring]
      exact hz.symm.dvd
    exact Nat.eq_zero_of_dvd_of_lt
      (Int.natCast_dvd_natCast.mp (hmr.dvd_of_dvd_mul_right hdvd_int)) hv
  rw [hcent, hcomm_a, hcomm_b]

/-- Center identification $Z(\mathrm{ZM}(m, n, r)) = \langle b^{o_m(r)} \rangle$. -/
theorem center_eq_zpowers_b_pow {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Subgroup.center (ZMGroup m n r) = Subgroup.zpowers (b m n r ^ mulOrderMod m r) := by
  refine le_antisymm (fun g hg ↦ ?_) (Subgroup.zpowers_le.mpr ?_)
  · obtain ⟨⟨u, v⟩, ⟨_, hv, hguv⟩, -⟩ := existsUnique_b_pow_mul_a_pow hm hn hrn g
    rw [hguv] at hg ⊢; obtain ⟨⟨k, rfl⟩, rfl⟩ :=
      (mem_center_b_pow_mul_a_pow_iff hn hmr hrn hv).mp hg
    rw [pow_zero, mul_one, pow_mul]; exact Subgroup.npow_mem_zpowers _ k
  · simpa using (mem_center_b_pow_mul_a_pow_iff (u := mulOrderMod m r) (v := 0) hn hmr hrn hm).mpr
      ⟨dvd_rfl, rfl⟩

/-- Cardinality of the center $|Z(\mathrm{ZM}(m, n, r))| = n / o_m(r)$. -/
theorem natCard_center {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(Subgroup.center (ZMGroup m n r)) = n / mulOrderMod m r := by
  have hd_pos : 0 < mulOrderMod m r := mulOrderMod_pos hm (coprime_of_pow_modEq_one hn hrn)
  have hd_dvd : mulOrderMod m r ∣ orderOf (b m n r) := by
    rw [orderOf_b hn hrn]; exact mulOrderMod_dvd_of_pow_modEq_one hrn
  rw [center_eq_zpowers_b_pow hm hn hmr hrn, Nat.card_zpowers,
    orderOf_pow_of_dvd hd_pos.ne' hd_dvd, orderOf_b hn hrn]

/-- Inner automorphism group order $|\mathrm{Inn}(\mathrm{ZM}(m, n, r))| = m o_m(r)$. -/
theorem natCard_innerAut {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1)) (hrn : r ^ n ≡ 1 [MOD m]) :
    Nat.card ↥(MulAut.innerAut (ZMGroup m n r)) = m * mulOrderMod m r := by
  let d := mulOrderMod m r
  have hnd_mul : d * (n / d) = n := Nat.mul_div_cancel' (mulOrderMod_dvd_of_pow_modEq_one hrn)
  have hnd_pos : 0 < n / d := Nat.pos_of_ne_zero fun h0 ↦ hn.ne' (by rw [← hnd_mul, h0, mul_zero])
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (ZMGroup m n r))
  rw [natCard m n r hn hrn, natCard_center hm hn hmr hrn,
    Nat.card_congr (MulAut.quotientCenterMulEquivInnerAut (ZMGroup m n r)).toEquiv] at hlag
  apply Nat.mul_right_cancel hnd_pos
  calc Nat.card ↥(MulAut.innerAut (ZMGroup m n r)) * (n / d)
      = m * n := hlag.symm
    _ = (m * d) * (n / d) := by rw [mul_assoc, hnd_mul]

/-- Concrete intended-domain benchmark: `ZMGroup 5 16 2` is a Z-group of order $80$ with
$o_5(2) = 4$, $|Z| = 4$, and $|\mathrm{Inn}| = 20$. -/
theorem benchmark_five_sixteen_two :
    mulOrderMod 5 2 = 4 ∧ IsZGroup (ZMGroup 5 16 2) ∧ Nat.card (ZMGroup 5 16 2) = 80 ∧
      Nat.card ↥(Subgroup.center (ZMGroup 5 16 2)) = 4 ∧
      Nat.card ↥(MulAut.innerAut (ZMGroup 5 16 2)) = 20 := by
  have hd : mulOrderMod 5 2 = 4 := by
    refine (orderOf_eq_iff (by decide : 0 < 4)).mpr ⟨by decide, fun k hk_lt hk_pos ↦ ?_⟩
    interval_cases k <;> decide
  have hmr : IsCoprime (5 : ℤ) ((2 : ℤ) - 1) := ⟨0, 1, by norm_num⟩
  have hrn : 2 ^ 16 ≡ 1 [MOD 5] := by decide
  refine ⟨hd, isZGroup (by decide) (by decide) (by decide) hrn,
    natCard 5 16 2 (by decide) hrn, ?_, ?_⟩ <;>
    simp [natCard_center (by decide) (by decide) hmr hrn,
      natCard_innerAut (by decide) (by decide) hmr hrn, hd]

end ZMGroup

namespace IsZGroup

/-- **Huppert's classification theorem**: a finite group $G$ is a Z-group if and only if
$G \simeq \mathrm{ZM}(m, n, r)$ for positive integers $m, n, r$ satisfying
$\gcd(m, n) = \gcd(m, r - 1) = 1$ and $r^n \equiv 1 \pmod m$. -/
theorem iff_exists_zmGroup_mulEquiv (G : Type*) [Group G] [Finite G] :
    IsZGroup G ↔
      ∃ m n r : ℕ, 0 < m ∧ 0 < n ∧ 0 < r ∧ m.Coprime n ∧
        IsCoprime (m : ℤ) ((r : ℤ) - 1) ∧ r ^ n ≡ 1 [MOD m] ∧
        Nonempty (G ≃* ZMGroup m n r) := by
  constructor
  · intro hG
    let N : Subgroup G := commutator G
    have : IsCyclic N := IsZGroup.isCyclic_commutator G
    obtain ⟨H, hH⟩ := Subgroup.exists_right_complement'_of_coprime hG.coprime_commutator_index
    have hAbH : Group.Abelianization G ≃* H := hH.symm.QuotientMulEquiv
    have : IsCyclic H := isCyclic_of_surjective _ hAbH.surjective
    let m : ℕ := Nat.card N; let n : ℕ := Nat.card H
    have hm : 0 < m := Nat.card_pos; have hn : 0 < n := Nat.card_pos
    have hn_idx : (commutator G).index = n := by
      rw [Subgroup.index_eq_card]; exact Nat.card_congr hAbH.toEquiv
    have hmn : m.Coprime n := hn_idx ▸ hG.coprime_commutator_index
    obtain ⟨x₀, hx₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := N)
    obtain ⟨y₀, hy₀_ord⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := H)
    let ga : G := x₀.1; let gb : G := y₀.1
    have hga_ord : orderOf ga = m := by rw [Subgroup.orderOf_coe, hx₀_ord]
    have hgb_ord : orderOf gb = n := by rw [Subgroup.orderOf_coe, hy₀_ord]
    have hga_m : ga ^ m = 1 := hga_ord ▸ pow_orderOf_eq_one ga
    have hgb_n : gb ^ n = 1 := hgb_ord ▸ pow_orderOf_eq_one gb
    have hzpow_ga : Subgroup.zpowers ga = commutator G := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr x₀.2) (by rw [Nat.card_zpowers, hga_ord])
    have hzpow_gb : Subgroup.zpowers gb = H := Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr y₀.2) (by rw [Nat.card_zpowers, hgb_ord])
    have hconj_mem : gb⁻¹ * ga * gb ∈ Subgroup.zpowers ga := by
      rw [hzpow_ga]; exact Subgroup.Normal.conj_mem' inferInstance ga x₀.2 gb
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    let r₀ : ℕ := (k % (m : ℤ)).toNat
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
    have hga_r₀ : ga ^ r₀ = gb⁻¹ * ga * gb := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k hm_int_pos.ne'),
        ← hga_ord, zpow_mod_orderOf, hk]
    let r : ℕ := if r₀ = 0 then m else r₀
    have hr_pos : 0 < r := by dsimp only [r]; split_ifs with h0; exacts [hm, Nat.pos_of_ne_zero h0]
    have hrel : gb⁻¹ * ga * gb = ga ^ r := by
      dsimp only [r]; split_ifs with h0
      · rw [← hga_r₀, h0, pow_zero, hga_m]
      · exact hga_r₀.symm
    have hconj_pow : ∀ u : ℕ, (gb ^ u)⁻¹ * ga * gb ^ u = ga ^ (r ^ u) := fun u ↦ by
      induction u with
      | zero => simp
      | succ u ih =>
        have hmap := map_pow (MulAut.conj gb⁻¹) ga (r ^ u)
        simp only [MulAut.conj_apply, inv_inv] at hmap
        calc (gb ^ (u + 1))⁻¹ * ga * gb ^ (u + 1)
            = gb⁻¹ * ((gb ^ u)⁻¹ * ga * gb ^ u) * gb := by rw [pow_succ]; group
          _ = ga ^ (r ^ (u + 1)) := by rw [ih, hmap, hrel, ← pow_mul, pow_succ']
    have hrn : r ^ n ≡ 1 [MOD m] := by
      rw [← hga_ord, ← pow_eq_pow_iff_modEq, ← hconj_pow n, hgb_n, inv_one, one_mul, mul_one,
        pow_one]
    let f : ZMGroup m n r →* G := ZMGroup.lift m n r ga gb hga_m hgb_n hrel
    have hf_surj : Function.Surjective f := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hH.sup_eq_top, sup_le_iff,
        ← hzpow_ga, ← hzpow_gb, Subgroup.zpowers_le, Subgroup.zpowers_le]
      exact ⟨⟨ZMGroup.a m n r, ZMGroup.lift_a m n r _ _ _ _ _⟩,
        ⟨ZMGroup.b m n r, ZMGroup.lift_b m n r _ _ _ _ _⟩⟩
    have hcard_G : Nat.card G = Nat.card (ZMGroup m n r) := by
      rw [Nat.card_congr (SemidirectProduct.mulEquivSubgroup hH).symm.toEquiv,
        SemidirectProduct.card, ZMGroup.natCard m n r hn hrn]
    have : Finite (ZMGroup m n r) := ZMGroup.finite hm hn hrn
    have hf_bij : Function.Bijective f := by
      classical
      let _ := Fintype.ofFinite (ZMGroup m n r); let _ := Fintype.ofFinite G
      exact (Fintype.bijective_iff_surjective_and_card f).mpr
        ⟨hf_surj, by simpa only [Nat.card_eq_fintype_card] using hcard_G.symm⟩
    let e : ZMGroup m n r ≃* G := MulEquiv.ofBijective f hf_bij
    let u := ZMGroup.conjUnit m n r hn hrn; let hu := ZMGroup.inv_conjUnit_pow_n m n r hn hrn
    let eSM := (ZMGroup.equivSplitMetacyclic m n r hn hrn).symm.trans e
    have hmr : IsCoprime (m : ℤ) ((r : ℤ) - 1) := by
      rw [ZMGroup.isCoprime_iff_commutator_splitMetacyclic hn hrn]
      apply Subgroup.map_injective (f := eSM.toMonoidHom) eSM.injective
      have hrange : eSM.toMonoidHom.range = ⊤ := MonoidHom.range_eq_top.mpr eSM.surjective
      have h1 : Subgroup.map eSM.toMonoidHom (commutator (SplitMetacyclicGroup m n u⁻¹ hu)) =
          commutator G := by
        rw [commutator_def, Subgroup.map_commutator, ← MonoidHom.range_eq_map, hrange,
          ← commutator_def]
      have h2 : Subgroup.map eSM.toMonoidHom
          (Subgroup.zpowers (SplitMetacyclicGroup.a m n u⁻¹ hu)) = commutator G := by
        rw [MonoidHom.map_zpowers, ← hzpow_ga]; congr 1; simp [eSM, e, f, u]
      rw [h1, h2]
    exact ⟨m, n, r, hm, hn, hr_pos, hmn, hmr, hrn, ⟨e.symm⟩⟩
  · rintro ⟨m, n, r, hm, hn, -, hmn, -, hrn, ⟨e⟩⟩
    have : IsZGroup (ZMGroup m n r) := ZMGroup.isZGroup hm hn hmn hrn
    exact IsZGroup.of_injective (f := e.toMonoidHom) e.injective

/-- In any finite Z-group $G$, two normal subgroups of equal cardinality are equal. -/
theorem eq_of_normal_of_natCard_eq {G : Type*} [Group G] [Finite G] [IsZGroup G]
    {N₁ N₂ : Subgroup G} [N₁.Normal] [N₂.Normal] (hcard : Nat.card N₁ = Nat.card N₂) :
    N₁ = N₂ := by
  let K : Subgroup G := commutator G
  have : IsCyclic K := IsZGroup.isCyclic_commutator G
  have : IsCyclic (G ⧸ K) := inferInstanceAs (IsCyclic (Group.Abelianization G))
  let m : ℕ := Nat.card K; let n : ℕ := Nat.card (G ⧸ K)
  have hmn : m.Coprime n := by
    simpa [m, n, Subgroup.index_eq_card] using IsZGroup.coprime_commutator_index G
  have hfactor : ∀ N : Subgroup G,
      Nat.card N = Nat.card ↥(N.subgroupOf K) * Nat.card ↥(N.map (QuotientGroup.mk' K)) ∧
        Nat.card ↥(N.subgroupOf K) ∣ m ∧ Nat.card ↥(N.map (QuotientGroup.mk' K)) ∣ n := fun N ↦ by
    let φ : N →* G ⧸ K := (QuotientGroup.mk' K).domRestrict N
    have hlag : Nat.card N = Nat.card φ.ker * Nat.card φ.range := by
      rw [← φ.ker.card_mul_index, Subgroup.index_ker]
    have hker_eq : Nat.card φ.ker = Nat.card ↥(N.subgroupOf K) :=
      Nat.card_congr ⟨fun x ↦ ⟨⟨x.1.1, (QuotientGroup.eq_one_iff _).mp x.2⟩, x.1.2⟩,
        fun y ↦ ⟨⟨y.1.1, y.2⟩, (QuotientGroup.eq_one_iff _).mpr y.1.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    rw [hker_eq, show φ.range = N.map (QuotientGroup.mk' K) by ext q; simp [φ]] at hlag
    exact ⟨hlag, Subgroup.card_subgroup_dvd_card _, Subgroup.card_subgroup_dvd_card _⟩
  obtain ⟨hcard₁, hdvd_m₁, hdvd_n₁⟩ := hfactor N₁; obtain ⟨hcard₂, hdvd_m₂, hdvd_n₂⟩ := hfactor N₂
  have hgcd_m : ∀ {a b : ℕ}, a ∣ m → b ∣ n → (a * b).gcd m = a := fun {a b} ha hb ↦ by
    rw [mul_comm, (hmn.symm.coprime_dvd_left hb).gcd_mul_left_cancel a, Nat.gcd_eq_left ha]
  have hsubK_card : Nat.card ↥(N₁.subgroupOf K) = Nat.card ↥(N₂.subgroupOf K) := by
    rw [← hgcd_m hdvd_m₁ hdvd_n₁, ← hcard₁, hcard, hcard₂, hgcd_m hdvd_m₂ hdvd_n₂]
  have hsubK_eq : N₁.subgroupOf K = N₂.subgroupOf K :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr hsubK_card
  have hinf_eq : N₁ ⊓ K = N₂ ⊓ K := by
    ext g; exact ⟨fun ⟨hg1, hgK⟩ ↦ ⟨(SetLike.ext_iff.mp hsubK_eq ⟨g, hgK⟩).mp hg1, hgK⟩,
      fun ⟨hg2, hgK⟩ ↦ ⟨(SetLike.ext_iff.mp hsubK_eq ⟨g, hgK⟩).mpr hg2, hgK⟩⟩
  have hmap_eq : N₁.map (QuotientGroup.mk' K) = N₂.map (QuotientGroup.mk' K) :=
    IsCyclic.subgroup_eq_iff_card_eq.mpr
      (Nat.mul_left_cancel (Nat.card_pos (α := ↥(N₂.subgroupOf K)))
        (by rw [← hcard₂, ← hcard, hcard₁, hsubK_card]))
  have hpow_inf : ∀ {S : Subgroup G} {w : G}, w ∈ S →
      w ^ Nat.card ↥(S.map (QuotientGroup.mk' K)) ∈ S ⊓ K := fun {S w} hw ↦ by
    refine ⟨S.pow_mem hw _, ?_⟩; change w ^ Nat.card ↥(S.map (QuotientGroup.mk' K)) ∈ K
    rw [← QuotientGroup.eq_one_iff, ← QuotientGroup.mk'_apply, map_pow]
    exact congrArg Subtype.val
      (pow_card_eq_one' : (⟨QuotientGroup.mk' K w, ⟨w, hw, rfl⟩⟩ : ↥(S.map (QuotientGroup.mk' K))) ^
        Nat.card ↥(S.map (QuotientGroup.mk' K)) = 1)
  have hle : ∀ {A B : Subgroup G} [A.Normal] [B.Normal],
      A ⊓ K = B ⊓ K → A.map (QuotientGroup.mk' K) = B.map (QuotientGroup.mk' K) →
      Nat.card ↥(A.map (QuotientGroup.mk' K)) ∣ n → A ≤ B := by
    intro A B _ hBN hAB_inf hAB_map hd_dvd x hxA
    let M : Subgroup G := A ⊓ K; let π : G →* G ⧸ M := QuotientGroup.mk' M
    let d : ℕ := Nat.card ↥(A.map (QuotientGroup.mk' K))
    obtain ⟨y, hyB, hyx⟩ := Subgroup.mem_map.mp (by rw [← hAB_map]; exact ⟨x, hxA, rfl⟩)
    let z : G := y⁻¹ * x
    have hzK : z ∈ K := QuotientGroup.eq.mp hyx
    have hxyz : x = y * z := by simp [z]
    have hcomm_π : Commute (π y) (π z) := by
      have hcomm_mem : ⁅y, z⁆ ∈ M := by
        rw [show M = A ⊓ K from rfl, hAB_inf]
        refine ⟨?_, Subgroup.commutator_mem_commutator (Subgroup.mem_top y) (Subgroup.mem_top z)⟩
        rw [show ⁅y, z⁆ = y * (z * y⁻¹ * z⁻¹) by rw [commutatorElement_def]; group]
        exact B.mul_mem hyB (hBN.conj_mem y⁻¹ (B.inv_mem hyB) z)
      have hπ1 : π ⁅y, z⁆ = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm_mem
      rw [commutatorElement_def, map_mul, map_mul, map_mul, map_inv, map_inv] at hπ1
      rw [commute_iff_eq]
      exact eq_of_mul_inv_eq_one (by simpa only [mul_inv_rev, inv_inv, mul_assoc] using hπ1)
    have hx_pow_M : (π x) ^ d = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]; exact hpow_inf hxA
    have hy_pow_M : (π y) ^ d = 1 := by
      rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff,
        show M = A ⊓ K from rfl, hAB_inf]
      exact (show d = Nat.card ↥(B.map (QuotientGroup.mk' K)) by rw [← hAB_map]) ▸ hpow_inf hyB
    have hz_pow_d : (π z) ^ d = 1 := by
      have hmul_pow : (π x) ^ d = (π y) ^ d * (π z) ^ d := by rw [hxyz, map_mul, hcomm_π.mul_pow]
      rwa [hx_pow_M, hy_pow_M, one_mul, eq_comm] at hmul_pow
    have hz_pow_m : (π z) ^ m = 1 := by
      have hzm_val : z ^ m = 1 := congrArg Subtype.val (pow_card_eq_one' : (⟨z, hzK⟩ : K) ^ m = 1)
      rw [← map_pow, hzm_val, map_one]
    have hord_dvd_one : orderOf (π z) ∣ 1 := by
      rw [← (hmn.symm.coprime_dvd_left hd_dvd).gcd_eq_one]
      exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_pow_d) (orderOf_dvd_of_pow_eq_one hz_pow_m)
    have hz_inf : z ∈ M := (QuotientGroup.eq_one_iff z).mp
      (orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hord_dvd_one))
    rw [show M = A ⊓ K from rfl, hAB_inf] at hz_inf
    rw [hxyz]; exact B.mul_mem hyB hz_inf.1
  exact le_antisymm (hle hinf_eq hmap_eq hdvd_n₁) (hle hinf_eq.symm hmap_eq.symm hdvd_n₂)

/-- Every normal subgroup of a finite Z-group is characteristic. -/
theorem characteristic_of_normal {G : Type*} [Group G] [Finite G] [IsZGroup G]
    (N : Subgroup G) [N.Normal] : N.Characteristic :=
  ⟨fun φ ↦ eq_of_normal_of_natCard_eq (Nat.card_congr (φ.toEquiv.subtypeEquiv fun _ ↦ Iff.rfl))⟩

end IsZGroup

end Papers.arxiv_2310_12372

end
