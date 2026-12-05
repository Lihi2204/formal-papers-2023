module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiru Chen, Zhixiong Chen, Jakob Obrovsky,
   Arne Winterhof, "Maximum-Order Complexity and 2-Adic Complexity", arXiv:2309.12769,
   https://arxiv.org/abs/2309.12769, DOI: https://doi.org/10.1109/tit.2024.3405946. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Trace.Defs
public import Papers.arxiv_2309_12769.LSequences
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.RingTheory.Trace.Basic

/-!
# Binary $m$-Sequences and Concrete Table Witnesses

Complexity properties of binary $m$-sequences over $\mathbb{F}_{2^r}$ (Section 5, citing
`\cite{TQ2010}`) and remaining concrete $\ell$-sequence and non-$\ell$-sequence FCSR witnesses
and memberships from Section 4.2 Tables 1 and 2 of Zhiru Chen, Zhixiong Chen, Jakob Obrovsky, and
Arne Winterhof, *Maximum-Order Complexity and 2-Adic Complexity* (`arXiv:2309.12769`):

## Main declarations
- `mSeq`, `mSeq_def`, `mSeq_apply`, `mSeq_eq_sum_frobenius`, `periodic_mSeq`,
  `minimalPeriodOf_mSeq`, `le_linearComplexity_of_minimalPeriodOf_eq_two_pow_sub_one`,
  `linearComplexity_mSeq_eq`, `connectionInt_mSeq`, `twoAdicComplexity_mSeq`,
  `exists_mSeq_witness_r2`.
- `table1_lSequence_large_examples`: $\ell$-sequences for $q \in \{5^4, 19^2, 19^3\}$.
- `table2_nonLSequence_q65`, `table2_nonLSequence_q93`, `table2_nonLSequence_q217`,
  `table2_nonLSequence_membership`: witnesses and universal membership for
  $q \in \{51, 63, 65, 93, 217\}$.

## Source correspondence
- Section 5 (`main.tex` lines 991–996, `\cite{TQ2010}`): binary $m$-sequences.
- Section 4.2 (`main.tex` lines 703–731): Tables 1–2.

## Formalization Notes
None. All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2309_12769

/-! ## Binary $m$-Sequences over $\mathbb{F}_{2^r}$ -/

/-- The binary $m$-sequence $m_n = \mathrm{Tr}(g^n)$ associated with a primitive element `g` of a
finite field `F` of characteristic `2`. -/
noncomputable def mSeq (F : Type*) [Field F] [Algebra (ZMod 2) F] (g : F) (n : ℕ) : ZMod 2 :=
  Algebra.trace (ZMod 2) F (g ^ n)

theorem mSeq_def (F : Type*) [Field F] [Algebra (ZMod 2) F] (g : F) :
    mSeq F g = fun n ↦ Algebra.trace (ZMod 2) F (g ^ n) := Eq.refl _

@[simp]
theorem mSeq_apply (F : Type*) [Field F] [Algebra (ZMod 2) F] (g : F) (n : ℕ) :
    mSeq F g n = Algebra.trace (ZMod 2) F (g ^ n) := Eq.refl _

private lemma finrank_zmod2_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) : Module.finrank (ZMod 2) F = r := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact Nat.pow_right_injective (by norm_num) (hcard ▸ FiniteField.pow_finrank_eq_card 2 F)

/-- Trace-Frobenius expansion of a binary $m$-sequence over a finite field of order $2^r$:
$\mathrm{Tr}(g^n) = \sum_{j=0}^{r-1} g^{2^j n}$. -/
theorem mSeq_eq_sum_frobenius (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (g : F) (n : ℕ) :
    algebraMap (ZMod 2) F (mSeq F g n) = ∑ j ∈ Finset.range r, g ^ (2 ^ j * n) := by
  rw [mSeq_apply, FiniteField.algebraMap_trace_eq_sum_pow, finrank_zmod2_eq hcard, Nat.card_zmod]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm]

private lemma ne_zero_of_orderOf_eq_two_pow_sub_one {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r)
    {g : F} (hg_prim : orderOf g = 2 ^ r - 1) : g ≠ 0 := by
  have hT : 1 ≤ 2 ^ r - 1 := by have := Nat.le_self_pow (by omega : r ≠ 0) 2; omega
  rintro rfl; have h1 : (0 : F) ^ (2 ^ r - 1) = 1 := hg_prim ▸ pow_orderOf_eq_one (0 : F)
  rw [zero_pow (by omega)] at h1; exact zero_ne_one h1

/-- For a primitive element `g` of a finite field of order $2^r$, `mSeq F g` is
$(2^r - 1)$-periodic. -/
theorem periodic_mSeq {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {r : ℕ} {g : F} (hg_prim : orderOf g = 2 ^ r - 1) :
    Function.Periodic (mSeq F g) (2 ^ r - 1) := fun n ↦ by
  simp only [mSeq_apply, pow_add, ← hg_prim, pow_orderOf_eq_one, mul_one]

private lemma trace_zmod2_nondegenerate {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {a : F} (ha : a ≠ 0) : ∃ b : F, Algebra.trace (ZMod 2) F (a * b) ≠ 0 := by
  have htr := (traceForm_nondegenerate (ZMod 2) F).1 a
  simp_rw [Algebra.traceForm_apply] at htr; by_contra! hf; exact ha (htr hf)
private lemma exists_trace_eq_one {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] :
    ∃ b : F, Algebra.trace (ZMod 2) F b = 1 := by
  obtain ⟨b, hb⟩ := trace_zmod2_nondegenerate (F := F) (a := 1) one_ne_zero
  exact ⟨b, ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) _).resolve_left (by simpa using hb)⟩
private lemma pow_injOn_range {F : Type*} [Field F] {r : ℕ} (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) :
    Set.InjOn (fun n ↦ g ^ n) (Finset.range (2 ^ r - 1)) := by
  have hT : 0 < 2 ^ r - 1 := by have := Nat.le_self_pow (by omega : r ≠ 0) 2; omega
  intro i hi j hj heq; rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hmod : i % (2 ^ r - 1) = j % (2 ^ r - 1) :=
    hg_prim ▸ (orderOf_pos_iff.mp (hg_prim ▸ hT)).pow_eq_pow_iff_modEq.mp heq
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
private lemma image_pow_range_eq_erase_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) :
    (Finset.range (2 ^ r - 1)).image (fun n ↦ g ^ n) = Finset.univ.erase 0 := by
  have hg_ne := ne_zero_of_orderOf_eq_two_pow_sub_one hr hg_prim
  refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
  · rcases Finset.mem_image.mp hx with ⟨n, _, rfl⟩
    exact Finset.mem_erase.mpr ⟨pow_ne_zero n hg_ne, Finset.mem_univ _⟩
  · rw [Finset.card_image_of_injOn (pow_injOn_range hr hg_prim), Finset.card_range,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, hcard]
private lemma exists_pow_eq_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) {b : F} (hb : b ≠ 0) :
    ∃ n < 2 ^ r - 1, g ^ n = b := by
  classical
  have hmem : b ∈ (Finset.range (2 ^ r - 1)).image (fun n ↦ g ^ n) :=
    (image_pow_range_eq_erase_zero hcard hr hg_prim).symm ▸
      Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩
  simpa [Finset.mem_image, Finset.mem_range] using hmem
private lemma mSeq_exists_ne_zero {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) : ∃ n : ℕ, mSeq F g n ≠ 0 := by
  obtain ⟨b, hb⟩ := exists_trace_eq_one (F := F)
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  obtain ⟨n, _, rfl⟩ := exists_pow_eq_of_ne_zero hcard hr hg_prim hb0
  exact ⟨n, by simp [mSeq_apply, hb]⟩

/-- The minimal period of a binary $m$-sequence over a finite field of order $2^r$ ($r \ge 1$)
equals $2^r - 1$. -/
theorem minimalPeriodOf_mSeq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) : minimalPeriodOf (mSeq F g) = 2 ^ r - 1 := by
  set T := 2 ^ r - 1
  have hT : 1 ≤ T := by have := Nat.le_self_pow (by omega : r ≠ 0) 2; omega
  have hper := periodic_mSeq hg_prim
  refine le_antisymm (minimalPeriodOf_le hT hper) ?_
  set d := minimalPeriodOf (mSeq F g); have hd_per := periodic_minimalPeriodOf hT hper
  have hgd1 : g ^ d = 1 := by
    by_contra hne
    obtain ⟨b, hb⟩ := trace_zmod2_nondegenerate (F := F) (sub_ne_zero.mpr hne)
    apply hb; rcases eq_or_ne b 0 with rfl | hb0
    · simp
    · obtain ⟨n, _, rfl⟩ := exists_pow_eq_of_ne_zero hcard hr hg_prim hb0
      rw [show (g ^ d - 1) * g ^ n = g ^ (n + d) - g ^ n by rw [sub_mul, one_mul, pow_add,
        mul_comm], map_sub, ← mSeq_apply, ← mSeq_apply, hd_per n, sub_self]
  exact Nat.le_of_dvd (minimalPeriodOf_pos hT hper) (hg_prim ▸ orderOf_dvd_of_pow_eq_one hgd1)

/-- Any nonzero binary sequence of minimal period $2^r - 1$ ($r \ge 1$) has linear complexity at
least $r$. -/
theorem le_linearComplexity_of_minimalPeriodOf_eq_two_pow_sub_one
    {s : ℕ → ZMod 2} {r : ℕ} (hr : 1 ≤ r) (hper_eq : minimalPeriodOf s = 2 ^ r - 1)
    (hnz : ∃ n : ℕ, s n ≠ 0) : r ≤ linearComplexity s := by
  set T := 2 ^ r - 1
  have hT : 1 ≤ T := by have := Nat.le_self_pow (by omega : r ≠ 0) 2; omega
  have hper : Function.Periodic s T := by
    have hne : ({k : ℕ | 0 < k ∧ Function.Periodic s k}).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr fun h ↦ by
        rw [minimalPeriodOf_def, h, Nat.sInf_empty] at hper_eq; omega
    rw [← hper_eq, minimalPeriodOf_def]; exact (Nat.sInf_mem hne).2
  have hpm : ∀ k x : ℕ, s (x + k * T) = s x := hper.nat_mul
  have hgen := generatesLinearSeq_linearComplexity ⟨T, generatesLinearSeq_of_periodic hT hper⟩
  set m := linearComplexity s
  by_contra hlt; have hm_lt : m < r := Nat.lt_of_not_le hlt
  rcases eq_or_ne m 0 with hm0 | hm_ne0
  · obtain ⟨c₀, hc₀⟩ := generatesLinearSeq_iff.mp (hm0 ▸ hgen)
    obtain ⟨n, hn⟩ := hnz; exact hn (by simpa using hc₀ n)
  · obtain ⟨c, hc⟩ := generatesLinearSeq_iff.mp hgen
    have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne0
    let state : ℕ → (Fin m → ZMod 2) := fun i k ↦ s (i + k.val)
    have hstate_nz : ∀ i : ℕ, state i ≠ 0 := fun i₀ hzero ↦ by
      have hvan : ∀ n : ℕ, i₀ ≤ n → s n = 0 := fun n ↦ by
        induction n using Nat.strong_induction_on with | ind n ih =>
          intro hin; by_cases hwin : n < i₀ + m
          · simpa [state, show i₀ + (n - i₀) = n by omega] using
              congr_fun hzero ⟨n - i₀, by omega⟩
          · rw [show n = (n - m) + m by omega, hc (n - m)]
            exact Finset.sum_eq_zero fun k _ ↦ by
              rw [ih (n - m + k.val) (by omega) (by omega), mul_zero]
      obtain ⟨n, hn⟩ := hnz
      have := hvan (n + i₀ * T) (by have := Nat.mul_le_mul_left i₀ hT; omega)
      rw [hpm i₀ n] at this; exact hn this
    have hcard_lt : (Finset.univ.erase (0 : Fin m → ZMod 2)).card < (Finset.range T).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Finset.card_range]
      have := Nat.pow_lt_pow_right (by omega : 1 < 2) hm_lt
      have := Nat.one_le_pow m 2 (by omega); omega
    obtain ⟨i, hi, j, hj, hij, hst⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun i _ ↦ Finset.mem_erase.mpr ⟨hstate_nz i, Finset.mem_univ _⟩)
    rw [Finset.mem_range] at hi hj
    obtain ⟨a, b, hab, hb, heq⟩ : ∃ a b : ℕ, a < b ∧ b < T ∧ state a = state b := by
      rcases lt_or_gt_of_ne hij with h1 | h1
      exacts [⟨i, j, h1, hj, hst⟩, ⟨j, i, h1, hi, hst.symm⟩]
    have hstep : ∀ t : ℕ, state (a + t) = state (b + t) := fun t ↦ by
      induction t with
      | zero => simpa using heq
      | succ t ih =>
        ext k; dsimp only [state]; by_cases hk : k.val + 1 < m
        · simpa [state, Nat.add_assoc, Nat.add_comm 1 k.val] using congr_fun ih ⟨k.val + 1, hk⟩
        · rw [show a + (t + 1) + k.val = (a + t) + m by omega,
            show b + (t + 1) + k.val = (b + t) + m by omega, hc (a + t), hc (b + t)]
          exact Finset.sum_congr rfl fun l _ ↦ by congr 1; exact congr_fun ih l
    have := minimalPeriodOf_le (by omega : 0 < b - a) fun n ↦ by
      have ha_le : a ≤ n + a * T := by have := Nat.mul_le_mul_left a hT; omega
      have ht0 : s (a + (n + a * T - a) + 0) = s (b + (n + a * T - a) + 0) :=
        congr_fun (hstep (n + a * T - a)) ⟨0, hm_pos⟩
      rw [show a + (n + a * T - a) + 0 = n + a * T by omega,
        show b + (n + a * T - a) + 0 = n + (b - a) + a * T by omega,
        hpm a n, hpm a (n + (b - a))] at ht0; exact ht0.symm
    omega

/-- A binary $m$-sequence over a finite field of order $2^r$ ($r \ge 1$) has linear complexity
equal to $r$. -/
theorem linearComplexity_mSeq_eq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) : linearComplexity (mSeq F g) = r := by
  refine le_antisymm ?_ (le_linearComplexity_of_minimalPeriodOf_eq_two_pow_sub_one hr
    (minimalPeriodOf_mSeq hcard hr hg_prim) (mSeq_exists_ne_zero hcard hr hg_prim))
  set P := minpoly (ZMod 2) g; set d := P.natDegree
  have : CharP F 2 := (Algebra.charP_iff (ZMod 2) F 2).mp (ZMod.charP 2)
  have haeval :
      (∑ k ∈ Finset.range d, algebraMap (ZMod 2) F (P.coeff k) * g ^ k) + g ^ d = 0 := by
    have h0 : Polynomial.aeval g P = 0 := minpoly.aeval (ZMod 2) g
    have hP : P.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral g)
    rw [P.as_sum_range_C_mul_X_pow, Finset.sum_range_succ] at h0
    simpa [hP.leadingCoeff] using h0
  refine (linearComplexity_le ?_).trans
    ((minpoly.natDegree_le g).trans (finrank_zmod2_eq hcard).le)
  rw [generatesLinearSeq_iff]; refine ⟨fun k ↦ P.coeff k.val, fun i ↦ ?_⟩
  have htr0 := congr_arg (fun q ↦ Algebra.trace (ZMod 2) F (g ^ i * q)) haeval
  rw [mul_zero, map_zero, mul_add, Finset.mul_sum, map_add, map_sum, ← pow_add, ← mSeq_apply,
    ← Fin.sum_univ_eq_sum_range _ d, add_comm] at htr0
  have hsum_tr : ∑ k : Fin d,
      Algebra.trace (ZMod 2) F (g ^ i * (algebraMap (ZMod 2) F (P.coeff k.val) * g ^ k.val)) =
      ∑ k : Fin d, P.coeff k.val * mSeq F g (i + k.val) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [mul_left_comm, ← pow_add, ← Algebra.smul_def, map_smul, smul_eq_mul, mSeq_apply]
  rw [hsum_tr] at htr0; exact CharTwo.add_eq_zero.mp htr0

private lemma card_fiber_addMonoidHom_eq {F G : Type*} [AddCommGroup F] [AddCommGroup G]
    [Fintype F] [Fintype G] [DecidableEq G] (φ : F →+ G) (hsurj : Function.Surjective φ)
    (y : G) :
    (Finset.univ.filter (fun x : F ↦ φ x = y)).card * Fintype.card G = Fintype.card F := by
  classical
  have heq : ∀ z : G, (Finset.univ.filter (fun x : F ↦ φ x = z)).card =
      (Finset.univ.filter (fun x : F ↦ φ x = 0)).card := fun z ↦ by
    obtain ⟨x0, rfl⟩ := hsurj z
    refine Finset.card_bij (fun x _ ↦ x - x0) (fun x hx ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by rw [map_sub, (Finset.mem_filter.mp hx).2, sub_self]⟩)
      (fun _ _ _ _ h ↦ sub_left_inj.mp h) (fun u hu ↦ ⟨u + x0, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [map_add, (Finset.mem_filter.mp hu).2, zero_add]⟩,
        add_sub_cancel_right u x0⟩)
  have hsum : ∑ z : G, (Finset.univ.filter (fun x : F ↦ φ x = z)).card = Fintype.card F := by
    rw [← Finset.card_biUnion fun z₁ _ z₂ _ hz ↦ Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      hz ((Finset.mem_filter.mp hx1).2.symm.trans (Finset.mem_filter.mp hx2).2)]
    congr 1; ext x; simp
  rw [heq y, mul_comm]; simpa [heq] using hsum
private lemma trace_fibers_card_eq_half {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) :
    (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1)).card = 2 ^ (r - 1) := by
  obtain ⟨b, hb1⟩ := exists_trace_eq_one (F := F)
  let φ : F →+ ZMod 2 := (Algebra.trace (ZMod 2) F).toAddMonoidHom
  have h := card_fiber_addMonoidHom_eq φ (fun y ↦ by
    rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) y with rfl | rfl <;>
      [exact ⟨0, map_zero φ⟩; exact ⟨b, hb1⟩]) 1
  rw [ZMod.card, hcard, show 2 ^ r = 2 ^ (r - 1) * 2 by
    rw [← pow_succ, Nat.sub_add_cancel hr]] at h
  exact Nat.eq_of_mul_eq_mul_right (by omega) h
private noncomputable def tracePairHom (F : Type*) [Field F] [Algebra (ZMod 2) F] (a : F) :
    F →+ ZMod 2 × ZMod 2 where
  toFun x := (Algebra.trace (ZMod 2) F x, Algebra.trace (ZMod 2) F (a * x))
  map_zero' := by simp
  map_add' x y := by simp [mul_add, map_add, Prod.mk_add_mk]
private lemma trace_pair_hom_surjective {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) : Function.Surjective (tracePairHom F a) := by
  let Φ := tracePairHom F a; change Function.Surjective Φ
  obtain ⟨u, hu⟩ := trace_zmod2_nondegenerate (F := F) (sub_ne_zero.mpr ha1)
  have hu_ne : Algebra.trace (ZMod 2) F u ≠ Algebra.trace (ZMod 2) F (a * u) := fun heq ↦
    hu (by rw [sub_mul, one_mul, map_sub, heq, sub_self])
  obtain ⟨b, hb1⟩ := exists_trace_eq_one (F := F)
  have hc2 : Algebra.trace (ZMod 2) F (a * (a⁻¹ * b)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]; exact hb1
  have h4 : ∀ p₁ p₂ q₁ q₂ y₁ y₂ : ZMod 2, (p₁, p₂) ≠ (0, 0) → (q₁, q₂) ≠ (0, 0) →
      (p₁, p₂) ≠ (q₁, q₂) → (y₁, y₂) = (0, 0) ∨ (y₁, y₂) = (p₁, p₂) ∨
        (y₁, y₂) = (q₁, q₂) ∨ (y₁, y₂) = (p₁, p₂) + (q₁, q₂) := by decide
  have hspan : ∀ xp xq : F, Φ xp ≠ (0, 0) → Φ xq ≠ (0, 0) → Φ xp ≠ Φ xq →
      ∀ y : ZMod 2 × ZMod 2, y ∈ Set.range Φ := fun xp xq hp0 hq0 hpq ⟨y₁, y₂⟩ ↦ by
    rcases h4 (Φ xp).1 (Φ xp).2 (Φ xq).1 (Φ xq).2 y₁ y₂ hp0 hq0 hpq with h | h | h | h
    exacts [⟨0, h ▸ map_zero Φ⟩, ⟨xp, h.symm⟩, ⟨xq, h.symm⟩, ⟨xp + xq, by rw [h, map_add]⟩]
  have hΦb0 : Φ b ≠ (0, 0) := fun h ↦ one_ne_zero (hb1.symm.trans (congr_arg Prod.fst h))
  by_cases hub : Φ u = Φ b
  · exact hspan b (a⁻¹ * b) hΦb0
      (fun h ↦ one_ne_zero (hc2.symm.trans (congr_arg Prod.snd h))) fun h ↦
      hu_ne <| ((congr_arg Prod.fst hub).trans hb1).trans
        ((congr_arg Prod.snd (hub.trans h)).trans hc2).symm
  · exact hspan u b (fun h ↦ hu_ne ((congr_arg Prod.fst h).trans (congr_arg Prod.snd h).symm))
      hΦb0 hub
private lemma trace_pair_fiber_one_one_card {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 2 ≤ r) {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    (Finset.univ.filter (fun x : F ↦
      Algebra.trace (ZMod 2) F x = 1 ∧ Algebra.trace (ZMod 2) F (a * x) = 1)).card =
      2 ^ (r - 2) := by
  have h := card_fiber_addMonoidHom_eq (tracePairHom F a)
    (trace_pair_hom_surjective ha0 ha1) (1, 1)
  rw [Fintype.card_prod, ZMod.card, hcard, show 2 ^ r = 2 ^ (r - 2) * (2 * 2) by
    rw [show (2 * 2 : ℕ) = 2 ^ 2 by rfl, ← pow_add, Nat.sub_add_cancel hr]] at h
  rw [show (Finset.univ.filter (fun x : F ↦ Algebra.trace (ZMod 2) F x = 1 ∧
      Algebra.trace (ZMod 2) F (a * x) = 1)) =
      Finset.univ.filter (fun x : F ↦ tracePairHom F a x = (1, 1)) by
    ext x; simp [tracePairHom, Prod.ext_iff]]
  exact Nat.eq_of_mul_eq_mul_right (by omega) h
private lemma sum_range_pow_eq_sum_univ {F : Type*} [Field F] [Fintype F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) (φ : F → ℕ) (hφ0 : φ 0 = 0) :
    ∑ n ∈ Finset.range (2 ^ r - 1), φ (g ^ n) = ∑ x : F, φ x := by
  classical
  have hsplit : ∑ x : F, φ x = ∑ x ∈ Finset.univ.erase 0, φ x := by
    simpa [hφ0] using (Finset.add_sum_erase Finset.univ φ (Finset.mem_univ 0)).symm
  rw [hsplit, ← image_pow_range_eq_erase_zero hcard hr hg_prim,
    Finset.sum_image (fun a ha b hb ↦ pow_injOn_range hr hg_prim ha hb)]
private lemma zmod_pow_eq_one_of_dvd {M a : ℕ} (h1 : 1 ≤ 2 ^ a) (hdvd : M ∣ 2 ^ a - 1) :
    (2 : ZMod M) ^ a = 1 := by
  have hz : ((2 ^ a - 1 : ℕ) : ZMod M) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rwa [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hz

/-- The minimal connection integer of a binary $m$-sequence over a finite field of order $2^r$
($r \ge 1$) equals $2^{2^r - 1} - 1$. -/
theorem connectionInt_mSeq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) :
    connectionInt (mSeq F g) = 2 ^ (2 ^ r - 1) - 1 := by
  classical
  set T := 2 ^ r - 1
  have hT_pos : 1 ≤ T := by have := Nat.le_self_pow (by omega : r ≠ 0) 2; omega
  have hper := periodic_mSeq hg_prim
  rw [connectionInt_eq_of_periodic hT_pos hper]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp [T]
  set M := 2 ^ T - 1
  suffices hcop : Nat.Coprime M (prefixDyadicSum (mSeq F g) T) by
    rw [hcop.gcd_eq_one, Nat.div_one]
  have hM_odd : Odd M := ⟨2 ^ (T - 1) - 1, by
    have := Nat.one_le_pow (T - 1) 2 (by omega)
    have : 2 ^ T = 2 * 2 ^ (T - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]
    omega⟩
  have hpowT_M : (2 : ZMod M) ^ T = 1 :=
    zmod_pow_eq_one_of_dvd (Nat.one_le_pow T 2 (by omega)) dvd_rfl
  set S := prefixDyadicSum (mSeq F g) T
  let Srev : ℕ := ∑ k ∈ Finset.range T, (mSeq F g k).val * 2 ^ (T - k)
  have hmul_val : ∀ x y : ZMod 2, x.val * y.val = if x = 1 ∧ y = 1 then 1 else 0 := by decide
  have hc0 : ∑ n ∈ Finset.range T, (mSeq F g n).val * (mSeq F g (n + 0)).val = 2 ^ (r - 1) := by
    let φ : F → ℕ := fun x ↦ if Algebra.trace (ZMod 2) F x = 1 then 1 else 0
    have hsum1 : ∑ n ∈ Finset.range T, (mSeq F g n).val * (mSeq F g (n + 0)).val =
        ∑ n ∈ Finset.range T, φ (g ^ n) :=
      Finset.sum_congr rfl fun n _ ↦ by simp [φ, mSeq_apply, hmul_val]
    rw [hsum1, sum_range_pow_eq_sum_univ hcard hr hg_prim φ (by simp [φ])]
    simpa [φ] using trace_fibers_card_eq_half hcard hr
  have hcj : ∀ j ∈ Finset.range (T - 1),
      ∑ n ∈ Finset.range T, (mSeq F g n).val * (mSeq F g (n + (j + 1))).val = 2 ^ (r - 2) := by
    intro j hj; rw [Finset.mem_range] at hj
    let ψ : F → ℕ := fun x ↦
      if Algebra.trace (ZMod 2) F x = 1 ∧ Algebra.trace (ZMod 2) F (g ^ (j + 1) * x) = 1
      then 1 else 0
    have hsum1 : ∑ n ∈ Finset.range T, (mSeq F g n).val * (mSeq F g (n + (j + 1))).val =
        ∑ n ∈ Finset.range T, ψ (g ^ n) := Finset.sum_congr rfl fun n _ ↦ by
      simp only [ψ, mSeq_apply, hmul_val, pow_add, mul_comm (g ^ n)]
    rw [hsum1, sum_range_pow_eq_sum_univ hcard hr hg_prim ψ (by simp [ψ])]
    simpa [ψ] using trace_pair_fiber_one_one_card hcard hr2
      (pow_ne_zero _ (ne_zero_of_orderOf_eq_two_pow_sub_one hr hg_prim)) fun h1 ↦ by
        have := Nat.le_of_dvd (by omega) (hg_prim ▸ orderOf_dvd_of_pow_eq_one h1); omega
  have hprod_id : (S : ZMod M) * (Srev : ZMod M) = (2 : ZMod M) ^ (r - 2) := by
    dsimp only [S, Srev]; rw [prefixDyadicSum_def]; push_cast; rw [Finset.sum_mul]
    have hinner : ∀ n ∈ Finset.range T,
        ((mSeq F g n).val : ZMod M) * (2 : ZMod M) ^ n *
          ∑ k ∈ Finset.range T, ((mSeq F g k).val : ZMod M) * (2 : ZMod M) ^ (T - k) =
        ∑ j ∈ Finset.range T, (((mSeq F g n).val * (mSeq F g (n + j)).val : ℕ) : ZMod M) *
            (2 : ZMod M) ^ (T - j) := fun n hn ↦ by
      rw [Finset.mem_range] at hn; rw [Finset.mul_sum]
      refine (Finset.sum_bij (fun j _ ↦ (n + j) % T)
        (fun j _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hT_pos))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          rw [Finset.mem_range] at hj₁ hj₂
          have hm : j₁ % T = j₂ % T := Nat.ModEq.add_left_cancel' n heq
          rwa [Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hm)
        (fun k hk ↦ ⟨(k + (T - n)) % T, Finset.mem_range.mpr (Nat.mod_lt _ hT_pos), by
          rw [Finset.mem_range] at hk
          rw [Nat.add_mod_mod, show n + (k + (T - n)) = k + T by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk]⟩)
        (fun j hj ↦ by
          rw [Finset.mem_range] at hj
          have hper_nj : mSeq F g ((n + j) % T) = mSeq F g (n + j) := by
            conv_rhs => rw [← Nat.div_add_mod (n + j) T, Nat.add_comm, Nat.mul_comm]
            exact (hper.nat_mul ((n + j) / T) ((n + j) % T)).symm
          have hpow_mod : (2 : ZMod M) ^ n * (2 : ZMod M) ^ (T - (n + j) % T) =
              (2 : ZMod M) ^ (T - j) := by
            rw [← pow_add]; by_cases hnj : n + j < T
            · rw [Nat.mod_eq_of_lt hnj, show n + (T - (n + j)) = T - j by omega]
            · rw [show n + j = (n + j - T) + T by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega : n + j - T < T),
                show n + (T - (n + j - T)) = (T - j) + T by omega, pow_add, hpowT_M, mul_one]
          rw [hper_nj, Nat.cast_mul, ← hpow_mod]; ring)).symm
    have hT1 : T = (T - 1) + 1 := by omega
    have hgeom : (∑ j ∈ Finset.range (T - 1), (2 : ZMod M) ^ (T - (j + 1))) + 1 = 0 := by
      have h1 := Finset.sum_range_succ (fun j ↦ (2 : ZMod M) ^ (T - (j + 1))) (T - 1)
      rw [← hT1, Nat.sub_self, pow_zero] at h1
      have h2 : ∑ j ∈ Finset.range T, (2 : ZMod M) ^ (T - (j + 1)) =
          ∑ u ∈ Finset.range T, (2 : ZMod M) ^ u := by
        rw [← Finset.sum_range_reflect (fun u : ℕ ↦ (2 : ZMod M) ^ u) T]
        exact Finset.sum_congr rfl fun j _ ↦ by congr 1; omega
      have h3 := geom_sum_mul (2 : ZMod M) T
      rw [show (2 : ZMod M) - 1 = 1 by ring, mul_one, hpowT_M, sub_self] at h3
      rw [← h1, h2, h3]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]; simp_rw [← Finset.sum_mul, Nat.cast_mul]
    rw [show Finset.range T = Finset.range ((T - 1) + 1) by rw [← hT1], Finset.sum_range_succ']
    simp only [← hT1, Nat.sub_zero, hpowT_M, mul_one]
    have hs1 : ∀ j ∈ Finset.range (T - 1), ∑ n ∈ Finset.range T,
        ((mSeq F g n).val : ZMod M) * ((mSeq F g (n + (j + 1))).val : ZMod M) =
        (2 : ZMod M) ^ (r - 2) := fun j hj ↦ by
      simpa using congr_arg (Nat.cast : ℕ → ZMod M) (hcj j hj)
    have hs0 : ∑ n ∈ Finset.range T, ((mSeq F g n).val : ZMod M) *
        ((mSeq F g (n + 0)).val : ZMod M) = (2 : ZMod M) ^ (r - 1) := by
      simpa using congr_arg (Nat.cast : ℕ → ZMod M) hc0
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hs1 j hj], ← Finset.mul_sum, hs0,
      eq_neg_of_add_eq_zero_left hgeom, show r - 1 = (r - 2) + 1 by omega, pow_succ]; ring
  have hunit2 : IsUnit ((2 : ZMod M) ^ (r - 2)) := ((ZMod.isUnit_iff_coprime 2 M).mpr
    (Nat.prime_two.coprime_iff_not_dvd.mpr hM_odd.not_two_dvd_nat)).pow (r - 2)
  exact ((ZMod.isUnit_iff_coprime S M).mp (isUnit_of_mul_isUnit_left (hprod_id ▸ hunit2))).symm

/-- The periodic $2$-adic complexity of a binary $m$-sequence over a finite field of order $2^r$
($r \ge 1$) equals $\log_2(2^{2^r - 1} - 1)$. -/
theorem twoAdicComplexity_mSeq {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {r : ℕ} (hcard : Fintype.card F = 2 ^ r) (hr : 1 ≤ r) {g : F}
    (hg_prim : orderOf g = 2 ^ r - 1) :
    twoAdicComplexity (mSeq F g) = Real.logb 2 (2 ^ (2 ^ r - 1) - 1 : ℝ) := by
  have h1 := Nat.one_le_pow (2 ^ r - 1) 2 (by omega)
  rw [twoAdicComplexity_def, connectionInt_mSeq hcard hr hg_prim, Nat.cast_sub h1, Nat.cast_pow,
    Nat.cast_ofNat, Nat.cast_one]

/-- Non-vacuity witness for binary $m$-sequences at $r = 2$: $\mathbb{F}_4$ with a primitive
element realizes minimal period `3`, linear complexity `2`, minimal connection integer `7`, and
$2$-adic complexity $\log_2(7)$. -/
theorem exists_mSeq_witness_r2 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F) (g : F),
      Fintype.card F = 2 ^ 2 ∧ orderOf g = 2 ^ 2 - 1 ∧
        minimalPeriodOf (mSeq F g) = 3 ∧ linearComplexity (mSeq F g) = 2 ∧
        connectionInt (mSeq F g) = 7 ∧ twoAdicComplexity (mSeq F g) = Real.logb 2 7 := by
  classical
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 2 ^ 2 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
  obtain ⟨u, hu⟩ := IsCyclic.exists_generator (α := (GaloisField 2 2)ˣ)
  have hord_u : orderOf (u : GaloisField 2 2) = 2 ^ 2 - 1 := by
    rw [orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hu, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  refine ⟨GaloisField 2 2, inferInstance, instFin, inferInstance, u, hcard, hord_u, ?_,
    linearComplexity_mSeq_eq hcard (by omega) hord_u, ?_, ?_⟩
  · simpa using minimalPeriodOf_mSeq hcard (by omega) hord_u
  · simpa using connectionInt_mSeq hcard (by omega) hord_u
  · simpa using (twoAdicComplexity_mSeq hcard (by omega) hord_u).trans (by norm_num)

/-! ## Prime-Power Order Lifting and Large Table 1 Witnesses -/

private lemma orderOf_eq_of_prime_set {G : Type*} [Monoid G] (a : G) {n : ℕ} (hn : 0 < n)
    (P : Finset ℕ) (hP : ∀ ℓ : ℕ, Nat.Prime ℓ → ℓ ∣ n → ℓ ∈ P)
    (hpow : a ^ n = 1) (hdiv : ∀ ℓ ∈ P, a ^ (n / ℓ) ≠ 1) : orderOf a = n := by
  have hdvd : orderOf a ∣ n := orderOf_dvd_of_pow_eq_one hpow
  refine le_antisymm (Nat.le_of_dvd hn hdvd) ?_
  by_contra hlt; rcases hdvd with ⟨q, hq⟩; have hq1 : 1 < q := by nlinarith
  set ℓ := q.minFac; obtain ⟨k, hqk⟩ := Nat.minFac_dvd q
  have hℓ := Nat.minFac_prime (by omega : q ≠ 1)
  exact hdiv ℓ (hP ℓ hℓ (hq ▸ dvd_mul_of_dvd_right ⟨k, hqk⟩ _)) (orderOf_dvd_iff_pow_eq_one.mp
    ⟨k, by rw [hq, hqk, show orderOf a * (ℓ * k) = (orderOf a * k) * ℓ by ring,
      Nat.mul_div_cancel _ hℓ.pos]⟩)
private lemma hensel_step_pow_prime {p s m : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hs : 1 ≤ s)
    (hm : ¬ p ∣ m) : ∃ m' : ℕ, ¬ p ∣ m' ∧ (1 + m * p ^ s) ^ p = 1 + m' * p ^ (s + 1) := by
  set a := m * p ^ s
  have hsplit : (1 + a) ^ p =
      1 + p * a + ∑ j ∈ Finset.range (p - 1), Nat.choose p (j + 2) * a ^ (j + 2) := by
    rw [add_comm 1 a, add_pow, show p + 1 = p - 1 + 2 by omega, Finset.sum_range_succ',
      Finset.sum_range_succ']
    simp only [one_pow, mul_one, Nat.cast_id, zero_add, Nat.choose_zero_right, pow_zero,
      Nat.choose_one_right, pow_one]
    rw [Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm, Nat.add_assoc]]; ring
  have hterm : ∀ j ∈ Finset.range (p - 1),
      p ^ (s + 2) ∣ Nat.choose p (j + 2) * a ^ (j + 2) := fun j hj ↦ by
    rw [Finset.mem_range] at hj
    have ha : p ^ ((j + 2) * s) ∣ a ^ (j + 2) := by
      dsimp only [a]; rw [mul_pow, ← pow_mul, mul_comm s (j + 2)]; exact dvd_mul_left _ _
    rcases eq_or_lt_of_le (by omega : j + 2 ≤ p) with hjp | hjl
    · rw [hjp] at ha ⊢; rw [Nat.choose_self, one_mul]
      exact (pow_dvd_pow p (by nlinarith : s + 2 ≤ p * s)).trans ha
    · rw [show p ^ (s + 2) = p * p ^ (s + 1) by rw [← pow_succ']]
      exact mul_dvd_mul (hp.dvd_choose_self (by omega) hjl)
        ((pow_dvd_pow p (by nlinarith : s + 1 ≤ (j + 2) * s)).trans ha)
  obtain ⟨t, ht⟩ := Finset.dvd_sum hterm
  refine ⟨m + t * p, fun hdvd ↦ hm ((Nat.dvd_add_left (dvd_mul_left p t)).mp hdvd), ?_⟩
  rw [hsplit, ht, show p ^ (s + 2) = p * p ^ (s + 1) by rw [← pow_succ'],
    show p * a = m * p ^ (s + 1) by dsimp [a]; rw [pow_succ]; ring]; ring
private lemma orderOf_two_prime_pow_of_sq {p : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p)
    (hsq : orderOf (2 : ZMod (p ^ 2)) = (p ^ 2).totient) :
    ∀ r : ℕ, 1 ≤ r → orderOf (2 : ZMod (p ^ r)) = (p ^ r).totient := by
  have htot2 : (p ^ 2).totient = p * (p - 1) := by
    rw [Nat.totient_prime_pow hp (by omega), pow_one]
  have hord1 : orderOf (2 : ZMod p) = p - 1 := by
    simpa [Nat.totient_prime hp] using orderOf_two_eq_totient_of_dvd (q := p ^ 2) (d := p)
      (hp.odd_of_ne_two (by omega)).pow hsq (dvd_pow_self p (by omega))
  have hbase : ∃ m : ℕ, ¬ p ∣ m ∧ 2 ^ (p - 1) = 1 + m * p := by
    have h1 := Nat.one_le_pow (p - 1) 2 (by omega)
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff (2 ^ (p - 1) - 1) p).mp (by
      rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        ← hord1, pow_orderOf_eq_one, sub_self])
    refine ⟨m, fun ⟨k, hmk⟩ ↦ ?_, by rw [mul_comm] at hm; omega⟩
    have hpow2 : (2 : ZMod (p ^ 2)) ^ (p - 1) = 1 :=
      zmod_pow_eq_one_of_dvd h1 ⟨k, by rw [hm, hmk]; ring⟩
    have hle := Nat.le_of_dvd (by omega : 0 < p - 1) (orderOf_dvd_of_pow_eq_one hpow2)
    rw [hsq, htot2] at hle; nlinarith [show 1 ≤ p - 1 by omega]
  have hlift : ∀ k : ℕ, ∃ m : ℕ, ¬ p ∣ m ∧ 2 ^ (p ^ k * (p - 1)) = 1 + m * p ^ (k + 1) := by
    intro k; induction k with
    | zero => simpa using hbase
    | succ k ih =>
      rcases ih with ⟨m, hm, hpow⟩
      obtain ⟨m', hm', hstep⟩ := hensel_step_pow_prime hp hp3 (by omega : 1 ≤ k + 1) hm
      exact ⟨m', hm', by rw [show p ^ (k + 1) * (p - 1) = (p ^ k * (p - 1)) * p by
        rw [pow_succ]; ring, pow_mul, hpow, hstep]⟩
  intro r hr; set k := r - 1; set T := p ^ k * (p - 1)
  rw [show r = k + 1 by omega, Nat.totient_prime_pow hp (by omega), show k + 1 - 1 = k by omega]
  obtain ⟨mk, _, hpowk⟩ := hlift k; set d := orderOf (2 : ZMod (p ^ (k + 1)))
  have hz_d : p ^ (k + 1) ∣ 2 ^ d - 1 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    rw [Nat.cast_sub (Nat.one_le_pow d 2 (by omega)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      pow_orderOf_eq_one, sub_self])
  obtain ⟨c, hdc⟩ := hord1 ▸ orderOf_dvd_of_pow_eq_one (zmod_pow_eq_one_of_dvd
    (Nat.one_le_pow d 2 (by omega)) ((dvd_pow_self p (by omega : k + 1 ≠ 0)).trans hz_d))
  have hc_dvd : c ∣ p ^ k := (Nat.mul_dvd_mul_iff_right (by omega : 0 < p - 1)).mp <| by
    rw [mul_comm, ← hdc]
    exact orderOf_dvd_of_pow_eq_one (zmod_pow_eq_one_of_dvd (Nat.one_le_pow T 2 (by omega))
      ⟨mk, by rw [hpowk, Nat.add_sub_cancel_left, mul_comm]⟩)
  obtain ⟨j, hj_le, rfl⟩ := (Nat.dvd_prime_pow hp).mp hc_dvd
  rcases eq_or_lt_of_le hj_le with rfl | hj_lt
  · rw [hdc]; ring
  · obtain ⟨mj, hmj, hpowj⟩ := hlift j
    rw [show d = p ^ j * (p - 1) by rw [hdc]; ring, hpowj, Nat.add_sub_cancel_left] at hz_d
    exact absurd ((Nat.mul_dvd_mul_iff_right (pow_pos hp.pos (j + 1))).mp
      (by rw [← pow_succ']; exact (pow_dvd_pow p (by omega : j + 2 ≤ k + 1)).trans hz_d)) hmj
private lemma lSeq_of_lift (p r q T M : ℕ) (hp : Nat.Prime p) (hp3 : 3 ≤ p) (hr : 1 ≤ r)
    (hq : q = p ^ r) (hsq : orderOf (2 : ZMod (p ^ 2)) = (p ^ 2).totient)
    (hT : p ^ (r - 1) * (p - 1) = T) (hnot : q ∉ ({3, 5, 9} : Finset ℕ))
    (hlow : 2 ^ (M - 1) < q) (hhigh : q ≤ 2 ^ M) (hM : 1 ≤ M) :
    IsBinaryLSequence (fcsrSeq 1 q) ∧ connectionInt (fcsrSeq 1 q) = q ∧
      minimalPeriodOf (fcsrSeq 1 q) = T ∧ maxOrderComplexity (fcsrSeq 1 q) = M := by
  have hodd := hp.odd_of_ne_two (by omega)
  have hprim := hq ▸ orderOf_two_prime_pow_of_sq hp hp3 hsq r hr
  have hq3 : 3 ≤ q := hq ▸ hp3.trans (Nat.le_self_pow (by omega) p)
  have hlseq := isBinaryLSequence_fcsrSeq (A := 1) hp hodd hr hq hprim (by omega)
    (Nat.coprime_one_left _)
  have hprops := fcsrSeq_properties (A := 1) hq3 (hq ▸ hodd.pow) (by omega)
    (Nat.coprime_one_left _)
  have hmoc := maxOrderComplexity_eq_of_isBinaryLSequence hlseq
  rw [hprops.2.2.1, ite_eq_right_iff.mpr fun h ↦ absurd h hnot] at hmoc
  have hceil : ⌈Real.logb 2 (q : ℝ)⌉ = (M : ℤ) := by
    rw [Int.ceil_eq_iff, Int.cast_natCast,
      show (M : ℝ) - 1 = ((M - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hM, Nat.cast_one]]
    refine ⟨(Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr ?_,
      (Real.logb_le_iff_le_rpow (by norm_num) (by positivity)).mpr ?_⟩ <;>
      (rw [Real.rpow_natCast]; exact_mod_cast ‹_›)
  rw [hceil, Nat.cast_inj] at hmoc
  exact ⟨hlseq, hprops.2.2.1,
    hprops.2.1.trans (hprim.trans (by rw [hq, Nat.totient_prime_pow hp hr, hT])), hmoc⟩

/-- Concrete binary $\ell$-sequence verification for $q \in \{5^4, 19^2, 19^3\}$, achieving
minimal periods $500, 342, 6498$ and maximum-order complexities $10, 9, 13$ respectively. -/
theorem table1_lSequence_large_examples :
    (IsBinaryLSequence (fcsrSeq 1 625) ∧ connectionInt (fcsrSeq 1 625) = 625 ∧
      minimalPeriodOf (fcsrSeq 1 625) = 500 ∧ maxOrderComplexity (fcsrSeq 1 625) = 10) ∧
    (IsBinaryLSequence (fcsrSeq 1 361) ∧ connectionInt (fcsrSeq 1 361) = 361 ∧
      minimalPeriodOf (fcsrSeq 1 361) = 342 ∧ maxOrderComplexity (fcsrSeq 1 361) = 9) ∧
    (IsBinaryLSequence (fcsrSeq 1 6859) ∧ connectionInt (fcsrSeq 1 6859) = 6859 ∧
      minimalPeriodOf (fcsrSeq 1 6859) = 6498 ∧ maxOrderComplexity (fcsrSeq 1 6859) = 13) := by
  have hp5 : Nat.Prime 5 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hord25 : orderOf (2 : ZMod (5 ^ 2)) = (5 ^ 2).totient := by
    rw [Nat.totient_prime_pow hp5 (by omega), pow_one]
    refine orderOf_eq_of_prime_set (2 : ZMod 25) (by decide) {2, 5} (fun ℓ hℓ hd ↦ ?_)
      (by decide) (by decide)
    rcases hℓ.dvd_mul.mp (by simpa using hd : ℓ ∣ 2 ^ 2 * 5) with h2 | h5
    · simp [(Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp (hℓ.dvd_of_dvd_pow h2)]
    · simp [(Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp h5]
  have hord361 : orderOf (2 : ZMod (19 ^ 2)) = (19 ^ 2).totient := by
    rw [Nat.totient_prime_pow hp19 (by omega), pow_one]
    have h19 : (2 : ZMod 361) ^ 19 = 116 := by decide
    have h171 : (2 : ZMod 361) ^ (19 * 9) = 360 := by rw [pow_mul, h19]; decide
    refine orderOf_eq_of_prime_set (2 : ZMod 361) (by decide) {2, 3, 19} (fun ℓ hℓ hd ↦ ?_)
      (by rw [show 19 * (19 - 1) = 19 * 9 * 2 by rfl, pow_mul, h171]; decide) ?_
    · rcases hℓ.dvd_mul.mp (by simpa using hd : ℓ ∣ 2 * 3 ^ 2 * 19) with h23 | h19d
      · rcases hℓ.dvd_mul.mp h23 with h2 | h3
        · simp [(Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp h2]
        · simp [(Nat.prime_dvd_prime_iff_eq hℓ (by decide)).mp (hℓ.dvd_of_dvd_pow h3)]
      · simp [(Nat.prime_dvd_prime_iff_eq hℓ hp19).mp h19d]
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro ℓ (rfl | rfl | rfl)
      · rw [show 19 * (19 - 1) / 2 = 19 * 9 by rfl, h171]; decide
      · rw [show 19 * (19 - 1) / 3 = 19 * 6 by rfl, pow_mul, h19]; decide
      · decide
  refine ⟨lSeq_of_lift 5 4 625 500 10 hp5 (by decide) (by decide) rfl hord25 (by decide)
      (by decide) (by decide) (by decide) (by decide),
    lSeq_of_lift 19 2 361 342 9 hp19 (by decide) (by decide) rfl hord361 (by decide) (by decide)
      (by decide) (by decide) (by decide),
    lSeq_of_lift 19 3 6859 6498 13 hp19 (by decide) (by decide) rfl hord361 (by decide)
      (by decide) (by decide) (by decide) (by decide)⟩

/-! ## Non-$\ell$-Sequence Witnesses and Universal Membership -/

private abbrev modOrderProp (q T : ℕ) : Prop :=
  3 ≤ q ∧ q % 2 = 1 ∧ 2 ≤ T ∧ (2 : ZMod q) ^ T = 1 ∧ ∀ m ∈ Finset.Ioo 0 T, (2 : ZMod q) ^ m ≠ 1
private abbrev orbImg (A q T : ℕ) : Finset ℕ := (Finset.range T).image (fun n ↦ (A * 2 ^ n) % q)
private abbrev sepProp (A q T M : ℕ) : Prop :=
  A < q ∧ Nat.Coprime A q ∧ 1 ≤ M ∧
    (orbImg A q T |>.image (· % 2 ^ M)).card = (orbImg A q T).card ∧
    (orbImg A q T |>.image (· % 2 ^ (M - 1))).card < (orbImg A q T).card
private lemma isLeast_sep_of_card_eq_and_lt (S : Finset ℕ) {M : ℕ} (hM : 1 ≤ M)
    (heq : (S.image (· % 2 ^ M)).card = S.card)
    (hlt : (S.image (· % 2 ^ (M - 1))).card < S.card) :
    IsLeast {k : ℕ | ∀ u ∈ S, ∀ v ∈ S, u ≠ v → u % 2 ^ k ≠ v % 2 ^ k} M := by
  refine ⟨fun u hu v hv huv hmod ↦ huv (Finset.card_image_iff.mp heq hu hv hmod), fun k hk ↦ ?_⟩
  by_contra hlt_k
  have hnot_inj : ¬ Set.InjOn (· % 2 ^ (M - 1)) S :=
    fun hi ↦ by rw [Finset.card_image_of_injOn hi] at hlt; omega
  simp only [Set.InjOn, Finset.mem_coe, not_forall] at hnot_inj
  rcases hnot_inj with ⟨u, hu, v, hv, hmod, hne⟩
  exact hk u hu v hv hne (by
    have hdvd : 2 ^ k ∣ 2 ^ (M - 1) := pow_dvd_pow 2 (by omega)
    rw [← Nat.mod_mod_of_dvd u hdvd, hmod, Nat.mod_mod_of_dvd v hdvd])
private lemma fcsr_witness_fast {A q T M : ℕ} (hq : modOrderProp q T) (hA : sepProp A q T M) :
    connectionInt (fcsrSeq A q) = q ∧ minimalPeriodOf (fcsrSeq A q) = T ∧
      maxOrderComplexity (fcsrSeq A q) = M := by
  rcases hq with ⟨hq3, hq2, hT2, hpowT, hIoo⟩; rcases hA with ⟨hAq, hcop, hM, heq, hlt⟩
  have hord : orderOf (2 : ZMod q) = T := (orderOf_eq_iff (by omega)).mpr
    ⟨hpowT, fun m hmn hm0 ↦ hIoo m (Finset.mem_Ioo.mpr ⟨hm0, hmn⟩)⟩
  obtain ⟨_, hT_eq, hq_eq, hA_eq⟩ := fcsrSeq_properties hq3 (Nat.odd_iff.mpr hq2) hAq hcop
  refine ⟨hq_eq, hT_eq.trans hord, ?_⟩
  rw [maxOrderComplexity_eq_iff_least_orbitResidues_connection _ (by omega), hA_eq, hq_eq,
    hT_eq.trans hord, orbitResidues_def]
  exact isLeast_sep_of_card_eq_and_lt _ hM heq hlt

/-- Non-$\ell$-sequence FCSR witnesses for $q = 65$ ($T = \mathrm{ord}_{65}(2) = 12 \ne 48$):
varying $A \in \{3, 1\}$ realizes both maximum-order complexities $\{4, 6\}$. -/
theorem table2_nonLSequence_q65 :
    (connectionInt (fcsrSeq 3 65) = 65 ∧ minimalPeriodOf (fcsrSeq 3 65) = 12 ∧
      maxOrderComplexity (fcsrSeq 3 65) = 4) ∧
    (connectionInt (fcsrSeq 1 65) = 65 ∧ minimalPeriodOf (fcsrSeq 1 65) = 12 ∧
      maxOrderComplexity (fcsrSeq 1 65) = 6) :=
  let hq : modOrderProp 65 12 := by decide
  ⟨fcsr_witness_fast hq (by decide), fcsr_witness_fast hq (by decide)⟩

/-- Non-$\ell$-sequence FCSR witnesses for $q = 93$ ($T = \mathrm{ord}_{93}(2) = 10 \ne 60$):
varying $A \in \{5, 7, 1\}$ realizes all three maximum-order complexities $\{4, 5, 6\}$. -/
theorem table2_nonLSequence_q93 :
    (connectionInt (fcsrSeq 5 93) = 93 ∧ minimalPeriodOf (fcsrSeq 5 93) = 10 ∧
      maxOrderComplexity (fcsrSeq 5 93) = 4) ∧
    (connectionInt (fcsrSeq 7 93) = 93 ∧ minimalPeriodOf (fcsrSeq 7 93) = 10 ∧
      maxOrderComplexity (fcsrSeq 7 93) = 5) ∧
    (connectionInt (fcsrSeq 1 93) = 93 ∧ minimalPeriodOf (fcsrSeq 1 93) = 10 ∧
      maxOrderComplexity (fcsrSeq 1 93) = 6) :=
  let hq : modOrderProp 93 10 := by decide
  ⟨fcsr_witness_fast hq (by decide), fcsr_witness_fast hq (by decide),
    fcsr_witness_fast hq (by decide)⟩

/-- Non-$\ell$-sequence FCSR witnesses for $q = 217$ ($T = \mathrm{ord}_{217}(2) = 15 \ne 180$):
varying $A \in \{5, 3, 1, 15\}$ realizes all four maximum-order complexities $\{5, 6, 7, 8\}$. -/
theorem table2_nonLSequence_q217 :
    (connectionInt (fcsrSeq 5 217) = 217 ∧ minimalPeriodOf (fcsrSeq 5 217) = 15 ∧
      maxOrderComplexity (fcsrSeq 5 217) = 5) ∧
    (connectionInt (fcsrSeq 3 217) = 217 ∧ minimalPeriodOf (fcsrSeq 3 217) = 15 ∧
      maxOrderComplexity (fcsrSeq 3 217) = 6) ∧
    (connectionInt (fcsrSeq 1 217) = 217 ∧ minimalPeriodOf (fcsrSeq 1 217) = 15 ∧
      maxOrderComplexity (fcsrSeq 1 217) = 7) ∧
    (connectionInt (fcsrSeq 15 217) = 217 ∧ minimalPeriodOf (fcsrSeq 15 217) = 15 ∧
      maxOrderComplexity (fcsrSeq 15 217) = 8) :=
  let hq : modOrderProp 217 15 := by decide
  ⟨fcsr_witness_fast hq (by decide), fcsr_witness_fast hq (by decide),
    fcsr_witness_fast hq (by decide), fcsr_witness_fast hq (by decide)⟩

private lemma orbitResidues_eq_of_mem_orbit {g A q T : ℕ} (hq : 0 < q) (hT : 0 < T)
    (hpowT : (2 : ZMod q) ^ T = 1) (hmem : A ∈ orbitResidues g q T) :
    orbitResidues A q T = orbitResidues g q T := by
  obtain ⟨k, hk, hgk⟩ := mem_orbitResidues_iff.mp hmem; have : NeZero q := ⟨by omega⟩
  have hzA : (A : ZMod q) = (g : ZMod q) * (2 : ZMod q) ^ k := by
    simpa [ZMod.natCast_mod] using congr_arg (Nat.cast : ℕ → ZMod q) hgk.symm
  have hzpow : ∀ m : ℕ, (2 : ZMod q) ^ m = (2 : ZMod q) ^ (m % T) := fun m ↦ by
    conv_lhs => rw [← Nat.div_add_mod m T, pow_add, pow_mul, hpowT, one_pow, one_mul]
  have hsub : ∀ x y s : ℕ, (x : ZMod q) = (y : ZMod q) * (2 : ZMod q) ^ s →
      orbitResidues x q T ⊆ orbitResidues y q T := fun x y s hxy u hu ↦ by
    obtain ⟨n, _, rfl⟩ := mem_orbitResidues_iff.mp hu
    refine mem_orbitResidues_iff.mpr ⟨(s + n) % T, Nat.mod_lt _ hT, ?_⟩
    have hv := congr_arg ZMod.val (show ((y * 2 ^ ((s + n) % T) : ℕ) : ZMod q) =
      ((x * 2 ^ n : ℕ) : ZMod q) by push_cast; rw [hxy, mul_assoc, ← pow_add, hzpow (s + n)])
    rwa [ZMod.val_natCast, ZMod.val_natCast] at hv
  exact Finset.Subset.antisymm (hsub A g k hzA) (hsub g A (T - k) (by
    rw [hzA, mul_assoc, ← pow_add, show k + (T - k) = T by omega, hpowT, mul_one]))
private def pow2Mod (q : ℕ) : ℕ → ℕ
  | 0 => 1 % q
  | n + 1 => (2 * pow2Mod q n) % q
private lemma pow2Mod_eq (q n : ℕ) : pow2Mod q n = 2 ^ n % q := by
  induction n with
  | zero => simp [pow2Mod] | succ n ih => simp [pow2Mod, ih, pow_succ', Nat.mul_mod_mod]
private lemma maxOrderComplexity_fcsrSeq_in_of_coset_cover {q T B1 B2 : ℕ}
    (hq : modOrderProp q T ∧ q ≤ B1 * B2) (reps : List (ℕ × ℕ)) (vals : Finset ℕ)
    (hreps : ∀ p ∈ reps, p.2 ∈ vals ∧ sepProp p.1 q T p.2)
    (hcov : (List.range B2).all (fun a ↦ (List.range B1).all (fun b ↦
      let A := B2 * b + a
      !(A < q && Nat.gcd A q == 1) ||
        reps.any (fun p ↦ (List.range T).any (fun n ↦ (p.1 * pow2Mod q n) % q == A))))) :
    ∀ A < q, Nat.Coprime A q → maxOrderComplexity (fcsrSeq A q) ∈ vals := by
  rcases hq with ⟨⟨hq3, hq2, hT2, hpowT, hIoo⟩, hqB⟩; intro A hAq hcop
  have hB2_pos : 0 < B2 := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hqB; omega
  have hcov_ab := (List.all_eq_true.mp (List.all_eq_true.mp hcov (A % B2)
    (List.mem_range.mpr (Nat.mod_lt A hB2_pos)))) (A / B2)
    (List.mem_range.mpr ((Nat.div_lt_iff_lt_mul hB2_pos).mpr (lt_of_lt_of_le hAq hqB)))
  dsimp only at hcov_ab
  rw [Nat.div_add_mod, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at hcov_ab
  rcases hcov_ab with ⟨h1 | h2⟩ | htrue
  · exact absurd hAq (by simpa using h1)
  · exact absurd hcop.gcd_eq_one (by simpa using h2)
  · rcases List.any_eq_true.mp htrue with ⟨p, hp_mem, hn_ex⟩
    rcases List.any_eq_true.mp hn_ex with ⟨n, hn_mem, hmod_eq⟩
    have hmod_nat : (p.1 * 2 ^ n) % q = A := by
      have he := eq_of_beq hmod_eq; rwa [pow2Mod_eq, Nat.mul_mod_mod] at he
    rcases hreps p hp_mem with ⟨hMvals, hp_sep⟩
    obtain ⟨_, hT_A, hq_A, hnum_A⟩ := fcsrSeq_properties hq3 (Nat.odd_iff.mpr hq2) hAq hcop
    obtain ⟨_, hT_p, hq_p, hnum_p⟩ :=
      fcsrSeq_properties hq3 (Nat.odd_iff.mpr hq2) hp_sep.1 hp_sep.2.1
    have hord : orderOf (2 : ZMod q) = T := (orderOf_eq_iff (by omega)).mpr
      ⟨hpowT, fun m hmn hm0 ↦ hIoo m (Finset.mem_Ioo.mpr ⟨hm0, hmn⟩)⟩
    have hleast := (maxOrderComplexity_eq_iff_least_orbitResidues_connection (fcsrSeq p.1 q)
      (by omega) p.2).mp (fcsr_witness_fast ⟨hq3, hq2, hT2, hpowT, hIoo⟩ hp_sep).2.2
    rw [hnum_p, hq_p, hT_p.trans hord, ← orbitResidues_eq_of_mem_orbit (by omega) (by omega)
      hpowT (mem_orbitResidues_iff.mpr ⟨n, List.mem_range.mp hn_mem, hmod_nat⟩)] at hleast
    rwa [(maxOrderComplexity_eq_iff_least_orbitResidues_connection (fcsrSeq A q) (by omega)
      p.2).mpr (by rwa [hnum_A, hq_A, hT_A.trans hord])]

/-- Universal maximum-order complexity memberships for all coprime FCSR sequences
$s_n = (A \cdot 2^{-n} \bmod q) \bmod 2$ with $q \in \{51, 63, 65, 93, 217\}$. -/
theorem table2_nonLSequence_membership :
    (∀ A < 51, Nat.Coprime A 51 → maxOrderComplexity (fcsrSeq A 51) ∈ ({4, 5} : Finset ℕ)) ∧
    (∀ A < 63, Nat.Coprime A 63 → maxOrderComplexity (fcsrSeq A 63) ∈ ({3, 4, 5} : Finset ℕ)) ∧
    (∀ A < 65, Nat.Coprime A 65 → maxOrderComplexity (fcsrSeq A 65) ∈ ({4, 6} : Finset ℕ)) ∧
    (∀ A < 93, Nat.Coprime A 93 → maxOrderComplexity (fcsrSeq A 93) ∈ ({4, 5, 6} : Finset ℕ)) ∧
    (∀ A < 217, Nat.Coprime A 217 →
      maxOrderComplexity (fcsrSeq A 217) ∈ ({5, 6, 7, 8} : Finset ℕ)) :=
  ⟨maxOrderComplexity_fcsrSeq_in_of_coset_cover (q := 51) (T := 8) (B1 := 8) (B2 := 8)
      (by decide) [(1, 5), (5, 4), (11, 4), (19, 5)] {4, 5} (by decide) (by decide),
    maxOrderComplexity_fcsrSeq_in_of_coset_cover (q := 63) (T := 6) (B1 := 8) (B2 := 8)
      (by decide) [(1, 5), (5, 4), (11, 3), (13, 3), (23, 4), (31, 5)] {3, 4, 5}
      (by decide) (by decide),
    maxOrderComplexity_fcsrSeq_in_of_coset_cover (q := 65) (T := 12) (B1 := 9) (B2 := 8)
      (by decide) [(1, 6), (3, 4), (7, 4), (11, 6)] {4, 6} (by decide) (by decide),
    maxOrderComplexity_fcsrSeq_in_of_coset_cover (q := 93) (T := 10) (B1 := 12) (B2 := 8)
      (by decide) [(1, 6), (5, 4), (7, 5), (11, 4), (17, 5), (23, 6)] {4, 5, 6}
      (by decide) (by decide),
    maxOrderComplexity_fcsrSeq_in_of_coset_cover (q := 217) (T := 15) (B1 := 16) (B2 := 14)
      (by decide) [(1, 7), (3, 6), (5, 5), (9, 6), (11, 5), (13, 6), (15, 8), (19, 5), (25, 6),
        (27, 7), (33, 8), (37, 5)] {5, 6, 7, 8} (by decide) (by decide)⟩

end Papers.arxiv_2309_12769
