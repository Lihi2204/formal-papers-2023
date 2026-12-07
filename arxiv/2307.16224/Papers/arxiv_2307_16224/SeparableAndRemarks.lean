module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224v1,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.FuchsExamples
public import Papers.arxiv_2307_16224.IFIAndConversion
public import Papers.arxiv_2307_16224.TorsionFreeISI

import Mathlib.Data.Nat.Factorization.Basic

/-!
# Separable Homogeneous Torsion-Free Groups and Non-IFI Counterexamples

This module formalizes the remaining separable-group statements and counterexample remarks from
Subsections 2.1, 2.2, and Section 3 of Chekhlov and Danchev (`arXiv:2307.16224v1`):

- **Separable homogeneous groups (`main.tex:657`)**: defines `IsSeparable`, proves closure under
  rank-$1$ rational subgroups (`IsSeparable.of_addSubgroup_rat`) and binary products
  (`IsSeparable.prod`, `IsHomogeneous.prod`), and proves that every separable homogeneous
  torsion-free group is si-simple (`IsSISimple.of_isSeparable_of_isHomogeneous`, citing Chekhlov
  `[C1, Proposition 1(1)]`).
- **Non-idempotent separable counterexamples (`main.tex:627, 733`)**: every separable homogeneous
  torsion-free group $G$ of non-idempotent type (and its square $G \times G$) is si-simple and an
  ISI-group yet not an IFI-group
  (`isSISimple_isISI_not_isIFI_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType`,
  `isSISimple_isISI_not_isIFI_prod_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType`),
  realized for every non-idempotent Baer type $\tau$
  (`exists_isSeparable_isSISimple_isISI_not_isIFI_of_not_isIdempotentType`) and unconditionally
  (`exists_isSeparable_isSISimple_isISI_not_isIFI`).
- **Idempotent rank-$\ge 2$ non-IFI counterexample (`main.tex:709`)**: for every $r \ge 2$,
  `FuchsMatrixGroup 2 1 (r - 1) π` is a homogeneous torsion-free group of idempotent type $[(0,
  0, \dots)]$ and rational rank $r > 1$ that is not an IFI-group (`\cite[Example 2.6]{CD1}`,
  `exists_isHomogeneous_isIdempotentType_ratRank_gt_one_not_isIFI`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224v1`):
  - Subsection 2.2 (2) (`main.tex:657`): `IsSeparable`, `isSeparable_def`,
    `IsSISimple.of_isSeparable_of_isHomogeneous`
  - Subsection 2.1 (`main.tex:627`) & Section 3 (`main.tex:733`): `IsSeparable.of_addSubgroup_rat`,
    `IsSeparable.prod`, `baerType_prod_eq`, `IsHomogeneous.prod`,
    `isSISimple_isISI_not_isIFI_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType`,
    `isSISimple_isISI_not_isIFI_prod_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType`,
    `exists_isSeparable_isSISimple_isISI_not_isIFI_of_not_isIdempotentType`,
    `exists_isSeparable_isSISimple_isISI_not_isIFI`
  - Section 3 (`main.tex:709`): `exists_isHomogeneous_isIdempotentType_ratRank_gt_one_not_isIFI`

## Formalization Notes

None.
-/

open scoped DirectSum TensorProduct

public section

namespace Papers.arxiv_2307_16224

section SeparableGroups

/-- A torsion-free abelian group $G$ is *separable* (`main.tex:627, 657, 733`) if every finite
subset of $G$ lies inside a finite-rank completely decomposable direct summand of $G$. -/
@[expose] def IsSeparable (G : Type*) [AddCommGroup G] : Prop :=
  IsAddTorsionFree G ∧
    ∀ F : Finset G, ∃ (C K : AddSubgroup G) (n : ℕ) (R : Fin n → AddSubgroup ℚ),
      IsCompl C K ∧ (∀ x ∈ F, x ∈ C) ∧ (∀ i, Nontrivial (R i)) ∧
        Nonempty (C ≃+ ⨁ i : Fin n, R i)

/-- Definitional characterization of `IsSeparable`. -/
theorem isSeparable_def (G : Type*) [AddCommGroup G] :
    IsSeparable G ↔ IsAddTorsionFree G ∧
      ∀ F : Finset G, ∃ (C K : AddSubgroup G) (n : ℕ) (R : Fin n → AddSubgroup ℚ),
        IsCompl C K ∧ (∀ x ∈ F, x ∈ C) ∧ (∀ i, Nontrivial (R i)) ∧
          Nonempty (C ≃+ ⨁ i : Fin n, R i) :=
  Iff.rfl

private lemma isAddTorsionFree_subtype {G : Type*} [AddCommGroup G] [hG : IsAddTorsionFree G]
    (H : AddSubgroup G) : IsAddTorsionFree H :=
  ⟨fun _ hn _ _ _ hab ↦ Subtype.ext
    (hG.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Subtype.val hab))⟩

private lemma baerType_eq_of_isCompl {G : Type*} [AddCommGroup G] {A K : AddSubgroup G}
    (hAK : IsCompl A K) (a : A) : baerType A a = baerType G (a : G) := by
  let e : A × K ≃+ G := addProdEquivOfIsCompl hAK
  let π : G →+ A := (AddMonoidHom.fst A K).comp e.symm.toAddMonoidHom
  have hπa : π (a : G) = a := by
    have he : e (a, 0) = (a : G) := by simp [e]
    rw [← he]
    simp [π]
  refine le_antisymm (baerType_le_map A.subtype a) ?_
  simpa [hπa] using baerType_le_map π (a : G)

private lemma prime_dvd_finset_prod {α : Type*} {p : ℕ} (hp : p.Prime)
    {s : Finset α} {f : α → ℕ} (h : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty] at h; exact absurd (Nat.dvd_one.mp h) hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hxd⟩ := ih h2; exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

private lemma pHeight_nsmul_pow {G : Type*} [AddCommGroup G] [hG : IsAddTorsionFree G]
    {q : ℕ} (hq : q.Prime) (a : G) (k : ℕ) :
    pHeight G q (q ^ k • a) = pHeight G q a + (k : ℕ∞) := by
  by_cases htop : pHeight G q a = ⊤
  · have htop' : pHeight G q (q ^ k • a) = ⊤ :=
      (pHeight_nsmul_eq_top_iff hq (pow_ne_zero k hq.ne_zero) a).mpr htop
    rw [htop, htop', top_add]
  · let m : ℕ := (pHeight G q a).toNat
    have hm : (m : ℕ∞) = pHeight G q a := ENat.natCast_toNat htop
    rw [← hm]
    have hmk : pHeight G q (q ^ k • a) = ((m + k : ℕ) : ℕ∞) := by
      refine le_antisymm ?_ ?_
      · refine sSup_le fun n hn ↦ ?_
        by_contra hlt
        rw [not_le] at hlt
        have hsucc : ((m + k + 1 : ℕ) : ℕ∞) ≤ n := Order.add_one_le_of_lt hlt
        obtain ⟨g, hg⟩ := hn (m + k + 1) hsucc
        have hg' : (q ^ k) • ((q ^ (m + 1)) • g) = (q ^ k) • a := by
          rw [← mul_nsmul', ← pow_add, show k + (m + 1) = m + k + 1 by omega]; exact hg
        have hcancel : (q ^ (m + 1)) • g = a := hG.eq_of_nsmul_eq_nsmul_of_addCommute
          (pow_ne_zero k hq.ne_zero) (AddCommute.all _ _) hg'
        have hle : ((m + 1 : ℕ) : ℕ∞) ≤ (m : ℕ∞) := by
          rw [hm]; exact (coe_le_pHeight_iff q a (m + 1)).mpr ⟨g, hcancel⟩
        have hle' : m + 1 ≤ m := Nat.cast_le.mp hle
        omega
      · rw [coe_le_pHeight_iff]
        obtain ⟨g, hg⟩ := (coe_le_pHeight_iff q a m).mp hm.le
        refine ⟨g, ?_⟩
        rw [add_comm m k, pow_add, mul_nsmul', hg]
    rw [hmk, Nat.cast_add]

private lemma pHeight_nsmul_finset_prod {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    (q : Nat.Primes) (a : G) (T : Finset Nat.Primes) (e : Nat.Primes → ℕ)
    (hndvd : ∀ t ∈ T, t ≠ q → ¬ q.1 ∣ t.1 ^ e t) :
    pHeight G q.1 ((∏ t ∈ T, t.1 ^ e t) • a) =
      if q ∈ T then pHeight G q.1 a + (e q : ℕ∞) else pHeight G q.1 a := by
  classical
  split_ifs with hq
  · have hsplit : ∏ t ∈ T, t.1 ^ e t =
        q.1 ^ e q * ∏ t ∈ T.erase q, t.1 ^ e t := by
      rw [← Finset.mul_prod_erase T _ hq]
    have hcop : ¬ q.1 ∣ ∏ t ∈ T.erase q, t.1 ^ e t := by
      intro hd
      obtain ⟨t, ht, hdt⟩ := prime_dvd_finset_prod q.2 hd
      exact hndvd t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht) hdt
    rw [hsplit, mul_nsmul', pHeight_nsmul_pow q.2, pHeight_nsmul_of_not_dvd q.2 hcop]
  · have hcop : ¬ q.1 ∣ ∏ t ∈ T, t.1 ^ e t := by
      intro hd
      obtain ⟨t, ht, hdt⟩ := prime_dvd_finset_prod q.2 hd
      exact hndvd t ht (fun h0 ↦ hq (h0 ▸ ht)) hdt
    exact pHeight_nsmul_of_not_dvd q.2 hcop a

private lemma exists_hom_of_pHeight_le {R₁ R₂ : AddSubgroup ℚ} {r₁ : R₁} {r₂ : R₂}
    (hr₁ : r₁ ≠ 0) (hle : ∀ q : Nat.Primes, pHeight R₁ q.1 r₁ ≤ pHeight R₂ q.1 r₂) :
    ∃ f : R₁ →+ R₂, f r₁ = r₂ := by
  have hr₁q : r₁.1 ≠ 0 := fun h0 ↦ hr₁ (Subtype.ext h0)
  have hdiv_step : ∀ D : ℕ, 0 < D →
      (∀ (q : Nat.Primes) (k : ℕ), q.1 ^ k ∣ D → (k : ℕ∞) ≤ pHeight R₁ q.1 r₁) →
      r₂.1 / (D : ℚ) ∈ R₂ := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro hDpos hD_pow
      by_cases hD1 : D = 1
      · subst hD1; simp
      · obtain ⟨q, hq, hqD⟩ := Nat.exists_prime_and_dvd hD1
        let k := D.factorization q
        have hkpos : 0 < k := hq.factorization_pos_of_dvd hDpos.ne' hqD
        have hqk_dvd : q ^ k ∣ D := Nat.ordProj_dvd D q
        let D' := D / q ^ k
        have hD_eq : D = q ^ k * D' := (Nat.mul_div_cancel' hqk_dvd).symm
        have hD'pos : 0 < D' := Nat.div_pos (Nat.le_of_dvd hDpos hqk_dvd) (pow_pos hq.pos k)
        have hD'lt : D' < D := Nat.div_lt_self hDpos (one_lt_pow₀ hq.one_lt hkpos.ne')
        have hq_ndvd : ¬ q ∣ D' := Nat.not_dvd_ordCompl hq hDpos.ne'
        have hcopD : Nat.Coprime (q ^ k) D' := (hq.coprime_iff_not_dvd.mpr hq_ndvd).pow_left k
        obtain ⟨u, v, huv⟩ := hcopD.isCoprime
        have hD'mem : r₂.1 / (D' : ℚ) ∈ R₂ :=
          ih D' hD'lt hD'pos fun r m hrm ↦ hD_pow r m (hrm.trans (Nat.div_dvd_of_dvd hqk_dvd))
        have hqk_mem : r₂.1 / ((q ^ k : ℕ) : ℚ) ∈ R₂ := by
          let q' : Nat.Primes := ⟨q, hq⟩
          have hkR₂ : (k : ℕ∞) ≤ pHeight R₂ q r₂ :=
            (hD_pow q' k hqk_dvd).trans (hle q')
          obtain ⟨y, hy⟩ := (coe_le_pHeight_iff q r₂ k).mp hkR₂
          have hy_eq : r₂.1 / ((q ^ k : ℕ) : ℚ) = y.1 := by
            have hq0 : ((q ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
            rw [div_eq_iff hq0, mul_comm]
            simpa [nsmul_eq_mul] using (congrArg Subtype.val hy).symm
          exact hy_eq ▸ y.2
        have hsplit : r₂.1 / (D : ℚ) =
            u • (r₂.1 / (D' : ℚ)) + v • (r₂.1 / ((q ^ k : ℕ) : ℚ)) := by
          have hq0 : ((q ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
          have hD'0 : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'pos.ne'
          have huv' : (u : ℚ) * ((q ^ k : ℕ) : ℚ) + (v : ℚ) * (D' : ℚ) = 1 := by
            exact_mod_cast huv
          have hD_q : (D : ℚ) = ((q ^ k : ℕ) : ℚ) * (D' : ℚ) := by exact_mod_cast hD_eq
          simp only [zsmul_eq_mul]
          calc r₂.1 / (D : ℚ)
              = ((u : ℚ) * ((q ^ k : ℕ) : ℚ) + (v : ℚ) * (D' : ℚ)) *
                  (r₂.1 / (((q ^ k : ℕ) : ℚ) * (D' : ℚ))) := by rw [huv', one_mul, hD_q]
            _ = (u : ℚ) * (r₂.1 / (D' : ℚ)) +
                  (v : ℚ) * (r₂.1 / ((q ^ k : ℕ) : ℚ)) := by field_simp [hq0, hD'0]
        exact hsplit ▸ R₂.add_mem (R₂.zsmul_mem hD'mem u) (R₂.zsmul_mem hqk_mem v)
  have hmem : ∀ x : R₁, (x.1 / r₁.1) * r₂.1 ∈ R₂ := fun x ↦ by
    let r : ℚ := x.1 / r₁.1
    have hmul : (x.1 / r₁.1) * r₂.1 = r.num • (r₂.1 / (r.den : ℚ)) := by
      have hreq : x.1 / r₁.1 = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      rw [hreq, zsmul_eq_mul]; ring
    rw [hmul]
    refine R₂.zsmul_mem (hdiv_step r.den r.den_pos fun q k hqk ↦ ?_) r.num
    rw [coe_le_pHeight_iff]
    have hcop_r : IsCoprime r.num (r.den : ℤ) := by
      have h' : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) := by
        exact_mod_cast r.reduced.isCoprime
      rcases Int.natAbs_eq r.num with hpos | hneg
      · exact hpos ▸ h'
      · exact hneg ▸ h'.neg_left
    obtain ⟨u, v, huv⟩ := hcop_r
    obtain ⟨d', hd'⟩ := hqk
    refine ⟨d' • (u • x + v • r₁), Subtype.ext ?_⟩
    have hrx : (r.den : ℚ) * x.1 = (r.num : ℚ) * r₁.1 := by
      have hr := Rat.mul_den_eq_num (q := r)
      change (x.1 / r₁.1) * (r.den : ℚ) = (r.num : ℚ) at hr
      rw [div_mul_eq_mul_div, div_eq_iff hr₁q] at hr
      linarith
    have hd_q : (r.den : ℚ) = (q.1 : ℚ) ^ k * (d' : ℚ) := by exact_mod_cast hd'
    have huv_q : (u : ℚ) * (r.num : ℚ) + (v : ℚ) * (r.den : ℚ) = 1 := by exact_mod_cast huv
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, nsmul_eq_mul,
      zsmul_eq_mul, Nat.cast_pow]
    calc (q.1 : ℚ) ^ k * ((d' : ℚ) * ((u : ℚ) * x.1 + (v : ℚ) * r₁.1))
        = (u : ℚ) * ((r.den : ℚ) * x.1) + (v : ℚ) * ((r.den : ℚ) * r₁.1) := by
            rw [hd_q]; ring
      _ = ((u : ℚ) * (r.num : ℚ) + (v : ℚ) * (r.den : ℚ)) * r₁.1 := by rw [hrx]; ring
      _ = r₁.1 := by rw [huv_q, one_mul]
  refine ⟨{
    toFun := fun x ↦ ⟨(x.1 / r₁.1) * r₂.1, hmem x⟩
    map_zero' := Subtype.ext (by simp)
    map_add' := fun a b ↦ Subtype.ext (by
      change ((a.1 + b.1) / r₁.1) * r₂.1 = (a.1 / r₁.1) * r₂.1 + (b.1 / r₁.1) * r₂.1
      ring) }, Subtype.ext ?_⟩
  simp [div_self hr₁q]

private lemma nonempty_addEquiv_of_baerType_eq {R₁ R₂ : AddSubgroup ℚ} {r₁ : R₁} {r₂ : R₂}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) (ht : baerType R₁ r₁ = baerType R₂ r₂) :
    Nonempty (R₁ ≃+ R₂) := by
  classical
  have hrel : CharacteristicRel (characteristicSeq R₁ r₁) (characteristicSeq R₂ r₂) :=
    Quotient.exact ht
  let Sfin : Finset Nat.Primes := hrel.1.toFinset
  let M₁ : ℕ := ∏ q ∈ Sfin, q.1 ^ (pHeight R₁ q.1 r₁).toNat
  let M₂ : ℕ := ∏ q ∈ Sfin, q.1 ^ (pHeight R₂ q.1 r₂).toNat
  have hM₁_pos : 0 < M₁ := Finset.prod_pos fun q _ ↦ pow_pos q.2.pos _
  have hM₂_pos : 0 < M₂ := Finset.prod_pos fun q _ ↦ pow_pos q.2.pos _
  have hS_ne_top : ∀ q ∈ Sfin,
      pHeight R₁ q.1 r₁ ≠ ⊤ ∧ pHeight R₂ q.1 r₂ ≠ ⊤ := fun q hqS ↦ by
    have hqne : pHeight R₁ q.1 r₁ ≠ pHeight R₂ q.1 r₂ := by
      simpa [Sfin, characteristicSeq_apply] using hqS
    refine ⟨fun h1 ↦ hqne (h1.trans ((hrel.2 q).mp h1).symm),
      fun h2 ↦ hqne (((hrel.2 q).mpr h2).trans h2.symm)⟩
  let r₁' : R₁ := M₂ • r₁
  let r₂' : R₂ := M₁ • r₂
  let _ : IsAddTorsionFree R₁ := isAddTorsionFree_subtype R₁
  let _ : IsAddTorsionFree R₂ := isAddTorsionFree_subtype R₂
  have hr₁' : r₁' ≠ 0 := by
    intro h0; apply hr₁
    exact (inferInstance : IsAddTorsionFree R₁).eq_of_nsmul_eq_nsmul_of_addCommute
      hM₂_pos.ne' (AddCommute.all _ _) (by simpa [r₁'] using h0)
  have hr₂' : r₂' ≠ 0 := by
    intro h0; apply hr₂
    exact (inferInstance : IsAddTorsionFree R₂).eq_of_nsmul_eq_nsmul_of_addCommute
      hM₁_pos.ne' (AddCommute.all _ _) (by simpa [r₂'] using h0)
  have hndvd_M : ∀ (q t : Nat.Primes) (k : ℕ), t ≠ q → ¬ q.1 ∣ t.1 ^ k := fun q t k htq hd ↦
    htq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 t.2).mp (q.2.dvd_of_dvd_pow hd)).symm)
  have hht_eq : ∀ q : Nat.Primes, pHeight R₁ q.1 r₁' = pHeight R₂ q.1 r₂' := fun q ↦ by
    have h1 := pHeight_nsmul_finset_prod q r₁ Sfin (fun t ↦ (pHeight R₂ t.1 r₂).toNat)
      (fun t _ hne ↦ hndvd_M q t _ hne)
    have h2 := pHeight_nsmul_finset_prod q r₂ Sfin (fun t ↦ (pHeight R₁ t.1 r₁).toNat)
      (fun t _ hne ↦ hndvd_M q t _ hne)
    dsimp [r₁', r₂', M₁, M₂]
    rw [h1, h2]
    by_cases hq : q ∈ Sfin
    · simp only [hq, ↓reduceIte]
      obtain ⟨hnt1, hnt2⟩ := hS_ne_top q hq
      have hn1 : ((pHeight R₁ q.1 r₁).toNat : ℕ∞) = pHeight R₁ q.1 r₁ := ENat.natCast_toNat hnt1
      have hn2 : ((pHeight R₂ q.1 r₂).toNat : ℕ∞) = pHeight R₂ q.1 r₂ := ENat.natCast_toNat hnt2
      conv_lhs => arg 1; rw [← hn1]
      conv_rhs => arg 1; rw [← hn2]
      exact add_comm _ _
    · simp only [hq, ↓reduceIte]
      by_contra hne
      exact hq (hrel.1.mem_toFinset.mpr (by simpa [characteristicSeq_apply] using hne))
  obtain ⟨f, hf⟩ := exists_hom_of_pHeight_le hr₁' fun q ↦ (hht_eq q).le
  obtain ⟨g, hg⟩ := exists_hom_of_pHeight_le hr₂' fun q ↦ (hht_eq q).ge
  have hgf : g.comp f = AddMonoidHom.id R₁ := by
    ext x
    have hr₁'q : r₁'.1 ≠ 0 := fun h0 ↦ hr₁' (Subtype.ext h0)
    have hgr₁ : g (f r₁') = r₁' := by rw [hf, hg]
    have hx_q : ∃ a b : ℤ, b ≠ 0 ∧ b • x = a • r₁' := by
      let r : ℚ := x.1 / r₁'.1
      refine ⟨r.num, (r.den : ℤ), Int.natCast_ne_zero.mpr r.den_nz, Subtype.ext ?_⟩
      simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
      have hr := Rat.mul_den_eq_num (q := r)
      change (x.1 / r₁'.1) * (r.den : ℚ) = (r.num : ℚ) at hr
      rw [div_mul_eq_mul_div, div_eq_iff hr₁'q] at hr
      linarith
    obtain ⟨a, b, hb0, hab⟩ := hx_q
    have hmap : b • (g (f x)) = b • x := by
      calc b • (g (f x)) = g (f (b • x)) := by simp [map_zsmul]
        _ = g (f (a • r₁')) := by rw [hab]
        _ = a • g (f r₁') := by simp [map_zsmul]
        _ = a • r₁' := by rw [hgr₁]
        _ = b • x := hab.symm
    have hmul : (b : ℚ) * (g (f x)).1 = (b : ℚ) * x.1 := by
      simpa [zsmul_eq_mul] using congrArg Subtype.val hmap
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hb0) hmul
  have hfg : f.comp g = AddMonoidHom.id R₂ := by
    ext y
    have hr₂'q : r₂'.1 ≠ 0 := fun h0 ↦ hr₂' (Subtype.ext h0)
    have hfg_r₂ : f (g r₂') = r₂' := by rw [hg, hf]
    have hy_q : ∃ a b : ℤ, b ≠ 0 ∧ b • y = a • r₂' := by
      let r : ℚ := y.1 / r₂'.1
      refine ⟨r.num, (r.den : ℤ), Int.natCast_ne_zero.mpr r.den_nz, Subtype.ext ?_⟩
      simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]
      have hr := Rat.mul_den_eq_num (q := r)
      change (y.1 / r₂'.1) * (r.den : ℚ) = (r.num : ℚ) at hr
      rw [div_mul_eq_mul_div, div_eq_iff hr₂'q] at hr
      linarith
    obtain ⟨a, b, hb0, hab⟩ := hy_q
    have hmap : b • (f (g y)) = b • y := by
      calc b • (f (g y)) = f (g (b • y)) := by simp [map_zsmul]
        _ = f (g (a • r₂')) := by rw [hab]
        _ = a • f (g r₂') := by simp [map_zsmul]
        _ = a • r₂' := by rw [hfg_r₂]
        _ = b • y := hab.symm
    have hmul : (b : ℚ) * (f (g y)).1 = (b : ℚ) * y.1 := by
      simpa [zsmul_eq_mul] using congrArg Subtype.val hmap
    exact mul_left_cancel₀ (Int.cast_ne_zero.mpr hb0) hmul
  exact ⟨{
    toFun := f
    invFun := g
    left_inv := fun x ↦ congrArg (· x) hgf
    right_inv := fun y ↦ congrArg (· y) hfg
    map_add' := f.map_add }⟩

private lemma exists_bezout_tuple : ∀ (n : ℕ) (a : Fin n → ℤ), a ≠ 0 →
    ∃ g : ℤ, 0 < g ∧ (∀ i : Fin n, g ∣ a i) ∧ ∃ u : Fin n → ℤ, ∑ i : Fin n, u i * a i = g := by
  intro n
  induction n with
  | zero => intro a ha; exact absurd (funext fun i ↦ i.elim0) ha
  | succ k ih =>
    intro a ha
    let a' : Fin k → ℤ := fun i ↦ a i.succ
    by_cases ha' : a' = 0
    · have ha0 : a 0 ≠ 0 := by
        intro h0; apply ha; ext i
        refine Fin.cases h0 (fun j ↦ congrFun ha' j) i
      let g : ℤ := (a 0).natAbs
      refine ⟨g, Int.natCast_pos.mpr (Int.natAbs_pos.mpr ha0), fun i ↦ ?_,
        Fin.cons (Int.sign (a 0)) 0, ?_⟩
      · refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact Int.natAbs_dvd.mpr dvd_rfl
        · rw [show a j.succ = 0 from congrFun ha' j]; exact dvd_zero _
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_mul, Finset.sum_const_zero,
          add_zero]
        rcases lt_or_gt_of_ne ha0 with hneg | hpos
        · simp [g, Int.sign_eq_neg_one_of_neg hneg, Int.ofNat_natAbs_of_nonpos hneg.le]
        · simp [g, Int.sign_eq_one_of_pos hpos, Int.natAbs_of_nonneg hpos.le]
    · obtain ⟨g', hg'pos, hg'dvd, u', hu'⟩ := ih a' ha'
      let d : ℕ := Int.gcd (a 0) g'
      let g : ℤ := (d : ℤ)
      have hg_pos : 0 < g := Int.natCast_pos.mpr (Int.gcd_pos_of_ne_zero_right (a 0) hg'pos.ne')
      have hd_eq : (d : ℤ) = a 0 * Int.gcdA (a 0) g' + g' * Int.gcdB (a 0) g' :=
        Int.gcd_eq_gcd_ab (a 0) g'
      refine ⟨g, hg_pos, fun i ↦ ?_,
        Fin.cons (Int.gcdA (a 0) g') (fun j ↦ Int.gcdB (a 0) g' * u' j), ?_⟩
      · refine Fin.cases (Int.gcd_dvd_left (a 0) g') (fun j ↦ ?_) i
        exact (Int.gcd_dvd_right (a 0) g').trans (hg'dvd j)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        calc Int.gcdA (a 0) g' * a 0 + ∑ j : Fin k, Int.gcdB (a 0) g' * u' j * a j.succ
            = a 0 * Int.gcdA (a 0) g' + Int.gcdB (a 0) g' * ∑ j : Fin k, u' j * a' j := by
                rw [mul_comm (Int.gcdA _ _), Finset.mul_sum]
                congr 1
                refine Finset.sum_congr rfl fun j _ ↦ by dsimp [a']; ring
          _ = a 0 * Int.gcdA (a 0) g' + g' * Int.gcdB (a 0) g' := by rw [hu', mul_comm g']
          _ = g := hd_eq.symm

private lemma exists_isCompl_rankOne_of_finFun {n : ℕ} {R : AddSubgroup ℚ}
    {x : Fin n → R} (hx : x ≠ 0) :
    ∃ A K : AddSubgroup (Fin n → R), IsCompl A K ∧ x ∈ A ∧ Nonempty (A ≃+ R) := by
  let D : ℕ := ∏ i : Fin n, (x i).1.den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ ↦ (x i).1.den_pos
  have hDq : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let a : Fin n → ℤ := fun i ↦ ((D / (x i).1.den : ℕ) : ℤ) * (x i).1.num
  have ha_rat : ∀ i : Fin n, (a i : ℚ) = (D : ℚ) * (x i).1 := fun i ↦ by
    have hdiv : ((D / (x i).1.den : ℕ) : ℚ) * ((x i).1.den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
    have hden_mul : (x i).1 * ((x i).1.den : ℚ) = ((x i).1.num : ℚ) := by
      conv_lhs => arg 1; rw [← Rat.num_div_den (x i).1]
      exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (x i).1.den_nz)
    calc (a i : ℚ) = ((D / (x i).1.den : ℕ) : ℚ) * ((x i).1.num : ℚ) := by
          dsimp [a]; push_cast; rfl
      _ = ((D / (x i).1.den : ℕ) : ℚ) * ((x i).1 * ((x i).1.den : ℚ)) := by rw [hden_mul]
      _ = (((D / (x i).1.den : ℕ) : ℚ) * ((x i).1.den : ℚ)) * (x i).1 := by ring
      _ = (D : ℚ) * (x i).1 := by rw [hdiv]
  have ha_ne : a ≠ 0 := by
    intro h0; apply hx; ext i
    have h0i : a i = 0 := congrFun h0 i
    have hq0 : (D : ℚ) * (x i).1 = 0 := by rw [← ha_rat i, h0i, Int.cast_zero]
    exact (mul_eq_zero.mp hq0).resolve_left hDq
  obtain ⟨g, hg_pos, hg_dvd, u, hu⟩ := exists_bezout_tuple n a ha_ne
  choose c hc using hg_dvd
  let r₀ : R := ∑ i : Fin n, u i • x i
  have hr₀_eq : r₀.1 = (g : ℚ) / (D : ℚ) := by
    have h1 : (D : ℚ) * r₀.1 = (g : ℚ) := by
      have hcoe : r₀.1 = ∑ i : Fin n, (u i : ℚ) * (x i).1 := by
        change (R.subtype (∑ i : Fin n, u i • x i) : ℚ) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by simp [zsmul_eq_mul]
      calc (D : ℚ) * r₀.1 = ∑ i : Fin n, (u i : ℚ) * ((D : ℚ) * (x i).1) := by
            rw [hcoe, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, ((u i * a i : ℤ) : ℚ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Int.cast_mul, ha_rat i]
        _ = ((∑ i : Fin n, u i * a i : ℤ) : ℚ) := by rw [Int.cast_sum]
        _ = (g : ℚ) := by rw [hu]
    exact eq_div_of_mul_eq hDq (mul_comm (D : ℚ) r₀.1 ▸ h1)
  let s : R →+ (Fin n → R) :=
    { toFun := fun r i ↦ c i • r
      map_zero' := by ext i; simp
      map_add' := fun r₁ r₂ ↦ by ext i; simp [smul_add] }
  let f : (Fin n → R) →+ R :=
    { toFun := fun z ↦ ∑ i : Fin n, u i • z i
      map_zero' := by simp
      map_add' := fun z₁ z₂ ↦ by simp [smul_add, Finset.sum_add_distrib] }
  have hfs : ∀ r : R, f (s r) = r := fun r ↦ by
    dsimp [f, s]
    have hsum : (∑ i : Fin n, u i • (c i • r)) = (∑ i : Fin n, u i * c i) • r := by
      apply Subtype.ext
      change R.subtype (∑ i : Fin n, u i • (c i • r)) =
        R.subtype ((∑ i : Fin n, u i * c i) • r)
      simp only [map_sum, map_zsmul, AddSubgroup.coe_subtype, zsmul_eq_mul, Int.cast_sum,
        Int.cast_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have huc : ∑ i : Fin n, u i * c i = 1 := by
      have hmul : g * (∑ i : Fin n, u i * c i) = g * 1 := by
        calc g * ∑ i : Fin n, u i * c i = ∑ i : Fin n, u i * (g * c i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = ∑ i : Fin n, u i * a i := by
              refine Finset.sum_congr rfl fun i _ ↦ by rw [← hc i]
          _ = g * 1 := by rw [hu, mul_one]
      exact mul_left_cancel₀ hg_pos.ne' hmul
    rw [hsum, huc, one_zsmul]
  have hsr₀ : s r₀ = x := by
    ext i
    change (c i • r₀).1 = (x i).1
    rw [AddSubgroup.coe_zsmul, zsmul_eq_mul, hr₀_eq]
    have hci : (g : ℚ) * (c i : ℚ) = (a i : ℚ) := by exact_mod_cast (hc i).symm
    calc (c i : ℚ) * ((g : ℚ) / (D : ℚ)) = ((g : ℚ) * (c i : ℚ)) / (D : ℚ) := by ring
      _ = (a i : ℚ) / (D : ℚ) := by rw [hci]
      _ = (x i).1 := by rw [ha_rat i, mul_div_cancel_left₀ _ hDq]
  have hsinj : Function.Injective s := fun r₁ r₂ h ↦ by
    have := congrArg f h
    simpa [hfs] using this
  have hcomp : IsCompl s.range f.ker := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨⟨r, hr⟩, hzf⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · have h0 : r = 0 := by simpa [← hr, hfs] using hzf
      simp [← hr, h0]
    · refine AddSubgroup.mem_sup.mpr ⟨s (f z), ⟨f z, rfl⟩, z - s (f z), ?_, by simp⟩
      change f (z - s (f z)) = 0
      rw [map_sub, hfs, sub_self]
  let e_s : R ≃+ s.range := AddEquiv.ofBijective s.rangeRestrict
    ⟨fun _ _ h ↦ hsinj (congrArg Subtype.val h), fun ⟨_, r, hr⟩ ↦ ⟨r, Subtype.ext hr⟩⟩
  exact ⟨s.range, f.ker, hcomp, hsr₀ ▸ ⟨r₀, rfl⟩, ⟨e_s.symm⟩⟩

private lemma exists_isCompl_rankOne_of_isSeparable {G : Type*} [AddCommGroup G]
    (hsep : IsSeparable G) (hhom : IsHomogeneous G) {x : G} (hx : x ≠ 0) :
    ∃ (A K : AddSubgroup G) (R : AddSubgroup ℚ),
      IsCompl A K ∧ x ∈ A ∧ Nontrivial R ∧ Nonempty (A ≃+ R) := by
  obtain ⟨C, K₁, n, R, hCK₁, hxC, hRnt, ⟨eC⟩⟩ := hsep.2 {x}
  have hx_mem : x ∈ C := hxC x (Finset.mem_singleton_self x)
  have hn : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    have he0 : eC ⟨x, hx_mem⟩ = 0 := Subsingleton.elim _ _
    exact hx (congrArg Subtype.val (eC.injective (he0.trans (map_zero eC).symm)))
  let i₀ : Fin n := ⟨0, hn⟩
  have hequiv_R : ∀ i : Fin n, Nonempty (R i ≃+ R i₀) := fun i ↦ by
    obtain ⟨ri, hri⟩ := @exists_ne (R i) (hRnt i) 0
    obtain ⟨ri₀, hri₀⟩ := @exists_ne (R i₀) (hRnt i₀) 0
    let gi : C := eC.symm (DirectSum.of (fun j : Fin n ↦ R j) i ri)
    let gi₀ : C := eC.symm (DirectSum.of (fun j : Fin n ↦ R j) i₀ ri₀)
    have hgi_ne : (gi : G) ≠ 0 := fun h0 ↦ hri <| by
      have hsub : gi = 0 := Subtype.ext h0
      have he := congrArg (fun f : ⨁ j : Fin n, R j ↦ f i) (congrArg eC hsub)
      simpa [gi] using he
    have hgi₀_ne : (gi₀ : G) ≠ 0 := fun h0 ↦ hri₀ <| by
      have hsub : gi₀ = 0 := Subtype.ext h0
      have he := congrArg (fun f : ⨁ j : Fin n, R j ↦ f i₀) (congrArg eC hsub)
      simpa [gi₀] using he
    have hbt_gi : baerType (R i) ri = baerType G (gi : G) := by
      have h1 : baerType C gi = baerType G (gi : G) := baerType_eq_of_isCompl hCK₁ gi
      let incl : R i →+ C := eC.symm.toAddMonoidHom.comp (DirectSum.of (fun j : Fin n ↦ R j) i)
      let proj : C →+ R i :=
        (DirectSum.component ℤ (Fin n) (fun j ↦ (R j : Type)) i).toAddMonoidHom.comp
          eC.toAddMonoidHom
      have h2 : baerType (R i) ri = baerType C gi := by
        refine le_antisymm (baerType_le_map incl ri) ?_
        have hp_eq : proj gi = ri := by
          dsimp [proj, gi]
          rw [eC.apply_symm_apply, ← DirectSum.apply_eq_component]
          exact DirectSum.of_eq_same (β := fun j ↦ (R j : Type)) i ri
        simpa [hp_eq] using baerType_le_map proj gi
      exact h2.trans h1
    have hbt_gi₀ : baerType (R i₀) ri₀ = baerType G (gi₀ : G) := by
      have h1 : baerType C gi₀ = baerType G (gi₀ : G) := baerType_eq_of_isCompl hCK₁ gi₀
      let incl : R i₀ →+ C := eC.symm.toAddMonoidHom.comp (DirectSum.of (fun j : Fin n ↦ R j) i₀)
      let proj : C →+ R i₀ :=
        (DirectSum.component ℤ (Fin n) (fun j ↦ (R j : Type)) i₀).toAddMonoidHom.comp
          eC.toAddMonoidHom
      have h2 : baerType (R i₀) ri₀ = baerType C gi₀ := by
        refine le_antisymm (baerType_le_map incl ri₀) ?_
        have hp_eq : proj gi₀ = ri₀ := by
          dsimp [proj, gi₀]
          rw [eC.apply_symm_apply, ← DirectSum.apply_eq_component]
          exact DirectSum.of_eq_same (β := fun j ↦ (R j : Type)) i₀ ri₀
        simpa [hp_eq] using baerType_le_map proj gi₀
      exact h2.trans h1
    exact nonempty_addEquiv_of_baerType_eq hri hri₀
      (hbt_gi.trans ((hhom.2.2 (gi : G) (gi₀ : G) hgi_ne hgi₀_ne).trans hbt_gi₀.symm))
  let φ_R : ∀ i : Fin n, R i ≃+ R i₀ := fun i ↦ Classical.choice (hequiv_R i)
  let eFin : C ≃+ (Fin n → R i₀) :=
    (eC.trans (DirectSum.addEquivProd (fun i ↦ (R i : Type)))).trans
      { toFun := fun f i ↦ φ_R i (f i)
        invFun := fun g i ↦ (φ_R i).symm (g i)
        left_inv := fun f ↦ funext fun i ↦ (φ_R i).symm_apply_apply (f i)
        right_inv := fun g ↦ funext fun i ↦ (φ_R i).apply_symm_apply (g i)
        map_add' := fun f₁ f₂ ↦ funext fun i ↦ map_add (φ_R i) (f₁ i) (f₂ i) }
  let xFin : Fin n → R i₀ := eFin ⟨x, hx_mem⟩
  have hxFin : xFin ≠ 0 := fun h0 ↦ hx <| by
    have := eFin.injective (h0.trans (map_zero eFin).symm)
    exact congrArg Subtype.val this
  let _ : Nontrivial (R i₀) := hRnt i₀
  obtain ⟨A', K', hA'K', hxA', ⟨eA'⟩⟩ := exists_isCompl_rankOne_of_finFun hxFin
  let A₀ : AddSubgroup C := A'.comap eFin.toAddMonoidHom
  let K₀ : AddSubgroup C := K'.comap eFin.toAddMonoidHom
  have hAK₀ : IsCompl A₀ K₀ := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun c ⟨hcA, hcK⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun c _ ↦ ?_)⟩
    · have h0 : eFin c = 0 := AddSubgroup.mem_bot.mp (hA'K'.disjoint.le_bot ⟨hcA, hcK⟩)
      exact eFin.injective (h0.trans (map_zero eFin).symm)
    · obtain ⟨a', ha', k', hk', hak⟩ :=
        AddSubgroup.mem_sup.mp (hA'K'.codisjoint.eq_top ▸ trivial : eFin c ∈ A' ⊔ K')
      refine AddSubgroup.mem_sup.mpr ⟨eFin.symm a', ?_, eFin.symm k', ?_, ?_⟩
      · change eFin (eFin.symm a') ∈ A'; simpa using ha'
      · change eFin (eFin.symm k') ∈ K'; simpa using hk'
      · apply eFin.injective; rw [map_add, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
        exact hak
  let A : AddSubgroup G := A₀.map C.subtype
  let K : AddSubgroup G := K₀.map C.subtype ⊔ K₁
  have hAK : IsCompl A K := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨hzA, hzK⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · obtain ⟨a, haA₀, rfl⟩ := AddSubgroup.mem_map.mp hzA
      obtain ⟨u, hu, v, hvK₁, huv⟩ := AddSubgroup.mem_sup.mp hzK
      obtain ⟨k, hkK₀, rfl⟩ := AddSubgroup.mem_map.mp hu
      have hdiff : ((a - k : C) : G) = v := by
        rw [AddSubgroup.coe_sub, sub_eq_iff_eq_add]; exact huv.symm.trans (add_comm _ _)
      have hvC : v ∈ C := hdiff ▸ (a - k).2
      have hv0 : v = 0 := AddSubgroup.mem_bot.mp (hCK₁.disjoint.le_bot ⟨hvC, hvK₁⟩)
      have hak : a = k := Subtype.ext (sub_eq_zero.mp (hdiff.trans hv0))
      have ha_bot : a = 0 := AddSubgroup.mem_bot.mp (hAK₀.disjoint.le_bot ⟨haA₀, hak ▸ hkK₀⟩)
      simp [ha_bot]
    · obtain ⟨c, hcC, k₁, hk₁, hck₁⟩ :=
        AddSubgroup.mem_sup.mp (hCK₁.codisjoint.eq_top ▸ trivial : z ∈ C ⊔ K₁)
      obtain ⟨a, haA₀, k₀, hk₀K₀, hak₀⟩ :=
        AddSubgroup.mem_sup.mp (hAK₀.codisjoint.eq_top ▸ trivial : (⟨c, hcC⟩ : C) ∈ A₀ ⊔ K₀)
      refine AddSubgroup.mem_sup.mpr ⟨(a : G), AddSubgroup.mem_map_of_mem C.subtype haA₀,
        (k₀ : G) + k₁, AddSubgroup.add_mem_sup (AddSubgroup.mem_map_of_mem C.subtype hk₀K₀) hk₁,
        ?_⟩
      have hc_eq : c = (a : G) + (k₀ : G) := congrArg Subtype.val hak₀.symm
      rw [← hck₁, hc_eq, add_assoc]
  have hxA : x ∈ A := AddSubgroup.mem_map.mpr ⟨⟨x, hx_mem⟩, hxA', rfl⟩
  let eA_A₀ : A₀ ≃+ A :=
    AddEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨(a.1 : G), AddSubgroup.mem_map_of_mem C.subtype a.2⟩
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : A₀ →+ A)
      ⟨fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg (fun z : A ↦ (z : G)) h)),
       fun ⟨_, hy⟩ ↦ let ⟨a, ha, hay⟩ := AddSubgroup.mem_map.mp hy; ⟨⟨a, ha⟩, Subtype.ext hay⟩⟩
  let eA₀_A' : A₀ ≃+ A' :=
    AddEquiv.ofBijective
      ({ toFun := fun a ↦ ⟨eFin a.1, a.2⟩
         map_zero' := Subtype.ext (map_zero eFin)
         map_add' := fun _ _ ↦ Subtype.ext (map_add eFin _ _) } : A₀ →+ A')
      ⟨fun _ _ h ↦ Subtype.ext (eFin.injective (congrArg Subtype.val h)),
       fun ⟨a', ha'⟩ ↦ ⟨⟨eFin.symm a', by change eFin (eFin.symm a') ∈ A'; simpa using ha'⟩,
         Subtype.ext (eFin.apply_symm_apply a')⟩⟩
  exact ⟨A, K, R i₀, hAK, hxA, inferInstance, ⟨eA_A₀.symm.trans (eA₀_A'.trans eA')⟩⟩

/-- Subsection 2.2 (2) (`main.tex:657`, `\cite[Proposition 1(1)]{C1}`): every separable homogeneous
torsion-free group is si-simple. -/
theorem IsSISimple.of_isSeparable_of_isHomogeneous {G : Type*} [AddCommGroup G] [Nontrivial G]
    (hsep : IsSeparable G) (hhom : IsHomogeneous G) : IsSISimple G := by
  refine ⟨‹_›, fun S hS ↦ ?_⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · refine Or.inr (eq_top_iff.mpr fun b _ ↦ ?_)
    by_cases hb0 : b = 0
    · exact hb0 ▸ S.zero_mem
    · obtain ⟨a, haS, ha0⟩ : ∃ a ∈ S, a ≠ 0 := by
        by_contra hno; push Not at hno; exact hSb (eq_bot_iff.mpr fun x hx ↦ hno x hx)
      obtain ⟨A, K₁, R₁, hAK₁, haA, hR₁nt, ⟨eA⟩⟩ :=
        exists_isCompl_rankOne_of_isSeparable hsep hhom ha0
      obtain ⟨B, K₂, R₂, hBK₂, hbB, _, ⟨eB⟩⟩ :=
        exists_isCompl_rankOne_of_isSeparable hsep hhom hb0
      let eAK : A × K₁ ≃+ G := addProdEquivOfIsCompl hAK₁
      let πA : G →+ A := (AddMonoidHom.fst A K₁).comp eAK.symm.toAddMonoidHom
      have hπA_self : ∀ y : A, πA (y : G) = y := fun y ↦ by
        have he : eAK (y, 0) = (y : G) := by simp [eAK]
        rw [← he]; simp [πA]
      let M : AddSubgroup A := S.comap A.subtype
      have hπS : ∀ s : S, πA (s : G) ∈ M := fun s ↦ by
        change (A.subtype (πA (s : G))) ∈ S
        exact (isStronglyInvariant_iff S).mp hS (A.subtype.comp (πA.comp S.subtype)) s
      have hMb : M ≠ ⊥ := fun hbot ↦ ha0 <| by
        have ham : (⟨a, haA⟩ : A) ∈ M := haS
        rw [hbot, AddSubgroup.mem_bot] at ham
        exact congrArg Subtype.val ham
      have hMsi : IsStronglyInvariant M := by
        rw [isStronglyInvariant_iff]
        intro ψ ⟨y, hyM⟩
        let gS : S →+ M :=
          { toFun := fun s ↦ ⟨πA (s : G), hπS s⟩
            map_zero' := Subtype.ext (by simp)
            map_add' := fun _ _ ↦ Subtype.ext (by simp) }
        have hmem : A.subtype (ψ (gS ⟨(y : G), hyM⟩)) ∈ S :=
          (isStronglyInvariant_iff S).mp hS (A.subtype.comp (ψ.comp gS)) ⟨(y : G), hyM⟩
        have hy_eq : gS ⟨(y : G), hyM⟩ = ⟨y, hyM⟩ := Subtype.ext (hπA_self y)
        rw [hy_eq] at hmem
        exact hmem
      have hAsi : IsSISimple A := (@isSISimple_of_addSubgroup_rat R₁ hR₁nt).congr eA.symm
      have hMt : M = ⊤ := (hAsi.2 M hMsi).resolve_left hMb
      have hAS : A ≤ S := fun y hyA ↦ (hMt ▸ trivial : (⟨y, hyA⟩ : A) ∈ M)
      have ha_ne_A : (⟨a, haA⟩ : A) ≠ 0 := fun h0 ↦ ha0 (congrArg Subtype.val h0)
      have hb_ne_B : (⟨b, hbB⟩ : B) ≠ 0 := fun h0 ↦ hb0 (congrArg Subtype.val h0)
      have hbt_eq : baerType A (⟨a, haA⟩ : A) = baerType B (⟨b, hbB⟩ : B) := by
        rw [baerType_eq_of_isCompl hAK₁ ⟨a, haA⟩, baerType_eq_of_isCompl hBK₂ ⟨b, hbB⟩]
        exact hhom.2.2 a b ha0 hb0
      have hR_eq : Nonempty (R₁ ≃+ R₂) := nonempty_addEquiv_of_baerType_eq
        (fun h0 ↦ ha_ne_A (eA.injective (h0.trans (map_zero eA).symm)))
        (fun h0 ↦ hb_ne_B (eB.injective (h0.trans (map_zero eB).symm)))
        (by rw [baerType_map_addEquiv eA ⟨a, haA⟩, baerType_map_addEquiv eB ⟨b, hbB⟩]; exact hbt_eq)
      obtain ⟨eR⟩ := hR_eq
      let eAB : A ≃+ B := (eA.trans eR).trans eB.symm
      let bA : A := eAB.symm ⟨b, hbB⟩
      have hbA_S : (bA : G) ∈ S := hAS bA.2
      let φ : S →+ G := B.subtype.comp (eAB.toAddMonoidHom.comp (πA.comp S.subtype))
      have hmem := (isStronglyInvariant_iff S).mp hS φ ⟨(bA : G), hbA_S⟩
      have hval : φ ⟨(bA : G), hbA_S⟩ = b := by
        have hbA_eq : πA (bA : G) = bA := hπA_self bA
        change (B.subtype (eAB (πA (bA : G)))) = b
        rw [hbA_eq, eAB.apply_symm_apply]
        rfl
      exact hval ▸ hmem

end SeparableGroups

section RemarksAndCounterexamples

/-- Every nontrivial additive subgroup of $\mathbb{Q}$ is separable (`IsSeparable`). -/
theorem IsSeparable.of_addSubgroup_rat (R : AddSubgroup ℚ) [Nontrivial R] : IsSeparable R := by
  refine ⟨inferInstance, fun _ ↦ ⟨⊤, ⊥, 1, fun _ ↦ R, isCompl_top_bot, fun _ _ ↦ trivial,
    fun _ ↦ ‹_›, ⟨?_⟩⟩⟩
  let e1 : R ≃+ (Fin 1 → R) :=
    { toFun := fun r _ ↦ r
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ (Subsingleton.elim i 0) ▸ rfl
      map_add' := fun _ _ ↦ rfl }
  exact AddSubgroup.topEquiv.trans
    (e1.trans (DirectSum.addEquivProd (fun _ : Fin 1 ↦ (R : Type))).symm)

/-- The binary product of separable torsion-free abelian groups is separable. -/
theorem IsSeparable.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hG : IsSeparable G) (hH : IsSeparable H) : IsSeparable (G × H) := by
  classical
  have htf : IsAddTorsionFree (G × H) :=
    ⟨fun _ hn _ _ _ hab ↦ Prod.ext
      (hG.1.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Prod.fst hab))
      (hH.1.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Prod.snd hab))⟩
  refine ⟨htf, fun F ↦ ?_⟩
  obtain ⟨C₁, K₁, n₁, R₁, hCK₁, hF₁, hR₁, ⟨e₁⟩⟩ := hG.2 (F.image Prod.fst)
  obtain ⟨C₂, K₂, n₂, R₂, hCK₂, hF₂, hR₂, ⟨e₂⟩⟩ := hH.2 (F.image Prod.snd)
  let C : AddSubgroup (G × H) := C₁.prod C₂
  let K : AddSubgroup (G × H) := K₁.prod K₂
  have hCK : IsCompl C K := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨a, b⟩ ⟨⟨haC, hbC⟩, ⟨haK, hbK⟩⟩ ↦ ?_),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ ?_)⟩
    · exact Prod.ext (AddSubgroup.mem_bot.mp (hCK₁.disjoint.le_bot ⟨haC, haK⟩))
        (AddSubgroup.mem_bot.mp (hCK₂.disjoint.le_bot ⟨hbC, hbK⟩))
    · obtain ⟨c₁, hc₁, k₁, hk₁, ha_eq⟩ :=
        AddSubgroup.mem_sup.mp (hCK₁.codisjoint.eq_top ▸ trivial : a ∈ C₁ ⊔ K₁)
      obtain ⟨c₂, hc₂, k₂, hk₂, hb_eq⟩ :=
        AddSubgroup.mem_sup.mp (hCK₂.codisjoint.eq_top ▸ trivial : b ∈ C₂ ⊔ K₂)
      exact AddSubgroup.mem_sup.mpr ⟨(c₁, c₂), ⟨hc₁, hc₂⟩, (k₁, k₂), ⟨hk₁, hk₂⟩,
        Prod.ext ha_eq hb_eq⟩
  have hFC : ∀ p ∈ F, p ∈ C := fun p hp ↦
    ⟨hF₁ p.1 (Finset.mem_image_of_mem Prod.fst hp), hF₂ p.2 (Finset.mem_image_of_mem Prod.snd hp)⟩
  let R : Fin (n₁ + n₂) → AddSubgroup ℚ := Fin.addCases R₁ R₂
  have hRL : ∀ i : Fin n₁, R₁ i = R (Fin.castAdd n₂ i) := fun i ↦ by
    dsimp [R]; rw [Fin.addCases_left]
  have hRR : ∀ j : Fin n₂, R₂ j = R (Fin.natAdd n₁ j) := fun j ↦ by
    dsimp [R]; rw [Fin.addCases_right]
  let eL : ∀ i : Fin n₁, R₁ i ≃+ R (Fin.castAdd n₂ i) := fun i ↦ AddEquiv.addSubgroupCongr (hRL i)
  let eR : ∀ j : Fin n₂, R₂ j ≃+ R (Fin.natAdd n₁ j) := fun j ↦ AddEquiv.addSubgroupCongr (hRR j)
  have hR : ∀ k : Fin (n₁ + n₂), Nontrivial (R k) :=
    Fin.addCases (motive := fun k ↦ Nontrivial (R k))
      (fun i ↦ (hRL i) ▸ hR₁ i) (fun j ↦ (hRR j) ▸ hR₂ j)
  let eC : C ≃+ C₁ × C₂ :=
    { toFun := fun ⟨p, hp⟩ ↦ (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
      invFun := fun q ↦ ⟨(q.1.1, q.2.1), q.1.2, q.2.2⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let eFin₁ : C₁ ≃+ ((i : Fin n₁) → R₁ i) :=
    e₁.trans (DirectSum.addEquivProd (fun i ↦ (R₁ i : Type)))
  let eFin₂ : C₂ ≃+ ((j : Fin n₂) → R₂ j) :=
    e₂.trans (DirectSum.addEquivProd (fun i ↦ (R₂ i : Type)))
  let eProd : ((i : Fin n₁) → R₁ i) × ((j : Fin n₂) → R₂ j) ≃+ ((k : Fin (n₁ + n₂)) → R k) :=
    { toFun := fun p ↦ Fin.addCases (motive := fun k ↦ R k)
        (fun i ↦ eL i (p.1 i)) (fun j ↦ eR j (p.2 j))
      invFun := fun f ↦
        (fun i ↦ (eL i).symm (f (Fin.castAdd n₂ i)), fun j ↦ (eR j).symm (f (Fin.natAdd n₁ j)))
      left_inv := fun ⟨f₁, f₂⟩ ↦ Prod.ext
        (funext fun i ↦ by
          dsimp only; rw [Fin.addCases_left]; exact (eL i).symm_apply_apply (f₁ i))
        (funext fun j ↦ by
          dsimp only; rw [Fin.addCases_right]; exact (eR j).symm_apply_apply (f₂ j))
      right_inv := fun f ↦ funext fun k ↦
        Fin.addCases (motive := fun k ↦
          Fin.addCases (motive := fun x ↦ R x)
            (fun i ↦ eL i ((eL i).symm (f (Fin.castAdd n₂ i))))
            (fun j ↦ eR j ((eR j).symm (f (Fin.natAdd n₁ j)))) k = f k)
          (fun i ↦ by rw [Fin.addCases_left]; exact (eL i).apply_symm_apply _)
          (fun j ↦ by rw [Fin.addCases_right]; exact (eR j).apply_symm_apply _) k
      map_add' := fun a b ↦ funext fun k ↦
        Fin.addCases (motive := fun k ↦
          Fin.addCases (motive := fun x ↦ R x) (fun i ↦ eL i ((a + b).1 i))
            (fun j ↦ eR j ((a + b).2 j)) k =
          Fin.addCases (motive := fun x ↦ R x) (fun i ↦ eL i (a.1 i))
            (fun j ↦ eR j (a.2 j)) k +
          Fin.addCases (motive := fun x ↦ R x) (fun i ↦ eL i (b.1 i))
            (fun j ↦ eR j (b.2 j)) k)
          (fun i ↦ by
            simp only [Fin.addCases_left, Prod.fst_add, Pi.add_apply, map_add])
          (fun j ↦ by
            simp only [Fin.addCases_right, Prod.snd_add, Pi.add_apply, map_add]) k }
  let eSum : C ≃+ ⨁ k : Fin (n₁ + n₂), R k :=
    (eC.trans (eFin₁.prodCongr eFin₂)).trans
      (eProd.trans (DirectSum.addEquivProd (fun k ↦ (R k : Type))).symm)
  exact ⟨C, K, n₁ + n₂, R, hCK, hFC, hR, ⟨eSum⟩⟩

/-- If $G$ and $H$ are homogeneous torsion-free groups sharing the type of nonzero elements
$a_0 \in G$ and $b_0 \in H$, then every nonzero element of $G \times H$ has type
$\tau_G(a_0)$. -/
theorem baerType_prod_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hhomG : IsHomogeneous G) (hhomH : IsHomogeneous H)
    {a₀ : G} {b₀ : H} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (ht : baerType G a₀ = baerType H b₀)
    {a : G} {b : H} (hab : (a, b) ≠ 0) :
    baerType (G × H) (a, b) = baerType G a₀ := by
  have hle : baerType G a₀ ≤ baerType (G × H) (a, b) := by
    have ha_le : baerType G a₀ ≤ baerType (G × H) (AddMonoidHom.inl G H a) := by
      by_cases ha : a = 0
      · rw [ha, map_zero, baerType_zero]; exact le_maxBaerType _
      · exact (hhomG.2.2 a₀ a ha₀ ha).symm ▸ baerType_le_map (AddMonoidHom.inl G H) a
    have hb_le : baerType G a₀ ≤ baerType (G × H) (AddMonoidHom.inr G H b) := by
      by_cases hb : b = 0
      · rw [hb, map_zero, baerType_zero]; exact le_maxBaerType _
      · exact (ht.trans (hhomH.2.2 b₀ b hb₀ hb)) ▸ baerType_le_map (AddMonoidHom.inr G H) b
    have hsplit : (a, b) = AddMonoidHom.inl G H a + AddMonoidHom.inr G H b := by
      ext <;> simp
    rw [hsplit]
    exact inf_le_baerType_add (baerType G a₀) ha_le hb_le
  have hge : baerType (G × H) (a, b) ≤ baerType G a₀ := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hab (Prod.ext ha hb0)
      exact (baerType_le_map (AddMonoidHom.snd G H) (a, b)).trans
        (le_of_eq ((hhomH.2.2 b b₀ hb hb₀).trans ht.symm))
    · exact (baerType_le_map (AddMonoidHom.fst G H) (a, b)).trans
        (le_of_eq (hhomG.2.2 a a₀ ha ha₀))
  exact le_antisymm hge hle

/-- If $G$ and $H$ are homogeneous torsion-free groups sharing the same Baer type, then
$G \times H$ is homogeneous. -/
theorem IsHomogeneous.prod {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (hhomG : IsHomogeneous G) (hhomH : IsHomogeneous H)
    {a₀ : G} {b₀ : H} (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0) (ht : baerType G a₀ = baerType H b₀) :
    IsHomogeneous (G × H) := by
  have hnt : Nontrivial (G × H) := ⟨⟨(a₀, 0), 0, fun h0 ↦ ha₀ (congrArg Prod.fst h0)⟩⟩
  have htf : IsAddTorsionFree (G × H) :=
    ⟨fun _ hn _ _ _ hab ↦ Prod.ext
      (hhomG.2.1.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _) (congrArg Prod.fst hab))
      (hhomH.2.1.eq_of_nsmul_eq_nsmul_of_addCommute hn (AddCommute.all _ _)
        (congrArg Prod.snd hab))⟩
  refine ⟨hnt, htf, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂ ↦ ?_⟩
  rw [baerType_prod_eq hhomG hhomH ha₀ hb₀ ht h₁,
    baerType_prod_eq hhomG hhomH ha₀ hb₀ ht h₂]

/-- Subsection 2.1 (`main.tex:627`): every separable homogeneous torsion-free group $G$ of a
non-idempotent type is si-simple and an ISI-group, yet not an IFI-group. -/
theorem isSISimple_isISI_not_isIFI_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType
    {G : Type*} [AddCommGroup G] (hsep : IsSeparable G) (hhom : IsHomogeneous G)
    {a : G} (ha : a ≠ 0) (hnidem : ¬ IsIdempotentType (baerType G a)) :
    IsSISimple G ∧ IsISI G ∧ ¬ IsIFI G := by
  have _ : Nontrivial G := hhom.1
  have _ : IsAddTorsionFree G := hhom.2.1
  have hsis : IsSISimple G := IsSISimple.of_isSeparable_of_isHomogeneous hsep hhom
  refine ⟨hsis, hsis.isISI, fun hIFI ↦ ?_⟩
  exact hnidem ((isSISimple_and_idempotent_of_isIFI_of_isAddTorsionFree hIFI).2 a ha)

/-- Section 3 (`main.tex:733`): if $G$ is a separable homogeneous torsion-free group of a
non-idempotent type, then $G \times G$ is separable, homogeneous of the same non-idempotent type,
si-simple, and an ISI-group, yet not an IFI-group. -/
theorem isSISimple_isISI_not_isIFI_prod_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType
    {G : Type*} [AddCommGroup G] (hsep : IsSeparable G) (hhom : IsHomogeneous G)
    {a : G} (ha : a ≠ 0) (hnidem : ¬ IsIdempotentType (baerType G a)) :
    IsSeparable (G × G) ∧ IsHomogeneous (G × G) ∧
      IsSISimple (G × G) ∧ IsISI (G × G) ∧ ¬ IsIFI (G × G) := by
  have hsep2 : IsSeparable (G × G) := hsep.prod hsep
  have hhom2 : IsHomogeneous (G × G) := hhom.prod hhom ha ha rfl
  have ha2 : (a, (0 : G)) ≠ 0 := fun h0 ↦ ha (congrArg Prod.fst h0)
  have hnid2 : ¬ IsIdempotentType (baerType (G × G) (a, (0 : G))) := by
    rw [baerType_prod_eq hhom hhom ha ha rfl ha2]; exact hnidem
  have ⟨hsis2, hisi2, hnifi2⟩ :=
    isSISimple_isISI_not_isIFI_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType
      hsep2 hhom2 ha2 hnid2
  exact ⟨hsep2, hhom2, hsis2, hisi2, hnifi2⟩

/-- Subsection 2.1 (`main.tex:627`) and Section 3 (`main.tex:733`): for every non-idempotent Baer
type $\tau$, there exists a separable homogeneous torsion-free group $G$ of type $\tau$ such that
both $G$ and $G \times G$ are si-simple and ISI-groups, yet neither is an IFI-group. -/
theorem exists_isSeparable_isSISimple_isISI_not_isIFI_of_not_isIdempotentType {τ : BaerType}
    (hnidem : ¬ IsIdempotentType τ) :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsSeparable G ∧ IsHomogeneous G ∧ (∀ x : G, x ≠ 0 → baerType G x = τ) ∧
        IsSISimple G ∧ IsISI G ∧ ¬ IsIFI G ∧
        IsSeparable (G × G) ∧ IsHomogeneous (G × G) ∧
        IsSISimple (G × G) ∧ IsISI (G × G) ∧ ¬ IsIFI (G × G) := by
  induction τ using Quotient.inductionOn with
  | h χ =>
    let G := ratTypeSubgroup χ
    have hsep : IsSeparable G := IsSeparable.of_addSubgroup_rat G
    have hhom : IsHomogeneous G := isHomogeneous_ratTypeSubgroup χ
    let g1 : G := ⟨1, one_mem_ratTypeSubgroup χ⟩
    have hg1 : g1 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
    have hbt : ∀ x : G, x ≠ 0 → baerType G x = Quotient.mk characteristicSetoid χ :=
      fun _ hx ↦ baerType_ratTypeSubgroup_eq χ hx
    have hnid : ¬ IsIdempotentType (baerType G g1) := by
      rw [hbt g1 hg1]; exact hnidem
    obtain ⟨hsis, hisi, hnifi⟩ :=
      isSISimple_isISI_not_isIFI_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType
        hsep hhom hg1 hnid
    obtain ⟨hsep2, hhom2, hsis2, hisi2, hnifi2⟩ :=
      isSISimple_isISI_not_isIFI_prod_of_isSeparable_of_isHomogeneous_of_not_isIdempotentType
        hsep hhom hg1 hnid
    exact ⟨G, inferInstance, hsep, hhom, hbt, hsis, hisi, hnifi,
      hsep2, hhom2, hsis2, hisi2, hnifi2⟩

/-- Unconditional existence of a separable homogeneous torsion-free group $G$ (`ratTypeSubgroup`
for the constant-$1$ sequence) such that both $G$ and $G \times G$ are si-simple and ISI-groups
yet neither is an IFI-group (`main.tex:627, 733`). -/
theorem exists_isSeparable_isSISimple_isISI_not_isIFI :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsSeparable G ∧ IsHomogeneous G ∧ IsSISimple G ∧ IsISI G ∧ ¬ IsIFI G ∧
        IsSeparable (G × G) ∧ IsHomogeneous (G × G) ∧
        IsSISimple (G × G) ∧ IsISI (G × G) ∧ ¬ IsIFI (G × G) := by
  let χ₁ : CharacteristicSeq := fun _ ↦ 1
  have hnid : ¬ IsIdempotentType (Quotient.mk characteristicSetoid χ₁) := by
    rintro ⟨χ, hrel_q, hχ⟩
    have hrel : CharacteristicRel χ χ₁ := Quotient.exact hrel_q
    let S : Finset ℕ := hrel.1.toFinset.image (fun p : Nat.Primes ↦ p.1)
    obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (S.sup id + 1)
    have hp_nmem : (⟨p, hp⟩ : Nat.Primes) ∉ hrel.1.toFinset := by
      intro hmem
      have hle : p ≤ S.sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨⟨p, hp⟩, hmem, rfl⟩)
      omega
    have hχp : χ ⟨p, hp⟩ = 1 := by
      by_contra hne
      exact hp_nmem (hrel.1.mem_toFinset.mpr hne)
    rcases hχ ⟨p, hp⟩ with h0 | htop
    · exact absurd (hχp.symm.trans h0) (by decide)
    · exact absurd (hχp.symm.trans htop) (by decide)
  obtain ⟨G, inst, hsep, hhom, _, hsis, hisi, hnifi, hsep2, hhom2, hsis2, hisi2, hnifi2⟩ :=
    exists_isSeparable_isSISimple_isISI_not_isIFI_of_not_isIdempotentType hnid
  exact ⟨G, inst, hsep, hhom, hsis, hisi, hnifi, hsep2, hhom2, hsis2, hisi2, hnifi2⟩

/-- Section 3 (`main.tex:709`, `\cite[Example 2.6]{CD1}`): for every $r \ge 2$, there exists a
homogeneous torsion-free group of idempotent type and rational rank $r > 1$ that is not an
IFI-group. -/
theorem exists_isHomogeneous_isIdempotentType_ratRank_gt_one_not_isIFI {r : ℕ} (hr : 2 ≤ r) :
    ∃ (G : Type) (_ : AddCommGroup G),
      IsHomogeneous G ∧ AddCommGroup.ratRank G = r ∧
        (∀ x : G, x ≠ 0 → IsIdempotentType (baerType G x)) ∧ ¬ IsIFI G := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨seq, hseq⟩ := exists_seq_padicInt_algebraicIndependent 2
  let s := r - 1
  have hs : 1 ≤ s := by omega
  let π : Fin 1 → Fin s → ℤ_[2] := fun _ j ↦ seq j.1
  let emb : (Fin 1 × Fin s) ↪ ℕ :=
    ⟨fun k ↦ k.2.1, fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦
      Prod.ext (Subsingleton.elim a₁ a₂) (Fin.ext h)⟩
  have hπ : AlgebraicIndependent ℚ (fun k : Fin 1 × Fin s ↦ (π k.1 k.2 : ℚ_[2])) :=
    hseq.comp emb emb.injective
  let G := FuchsMatrixGroup 2 1 s π
  have hhom : IsHomogeneous G := isHomogeneous_fuchsMatrixGroup 2 hs π hπ
  have hrankG : AddCommGroup.ratRank G = r := by
    rw [ratRank_fuchsMatrixGroup]; omega
  refine ⟨G, inferInstance, hhom, hrankG, fun x hx ↦ ?_, fun hIFI ↦ ?_⟩
  · rw [baerType_fuchsMatrixGroup_eq_zero 2 hs π hπ hx]
    exact isIdempotentType_zero
  · let F : AddSubgroup G :=
      { carrier := {x : G | ∀ j : Fin s, x.1 (Fin.natAdd 1 j) = 0}
        zero_mem' := fun _ ↦ rfl
        add_mem' := fun {a b} ha hb j ↦ by
          change a.1 (Fin.natAdd 1 j) + b.1 (Fin.natAdd 1 j) = 0
          rw [ha j, hb j, add_zero]
        neg_mem' := fun {a} ha j ↦ by
          change -a.1 (Fin.natAdd 1 j) = 0
          rw [ha j, neg_zero] }
    have hFfi : IsFullyInvariant F := (isFullyInvariant_iff F).mpr fun φ x hx j ↦ by
      obtain ⟨k, hk⟩ := end_eq_zsmul_fuchsMatrixGroup 2 hs π hπ φ
      rw [hk x]
      change (k : ℚ) * x.1 (Fin.natAdd 1 j) = 0
      rw [hx j, mul_zero]
    let e₀_val : G := ⟨stdBasis (1 + s) (Fin.castAdd s 0),
      stdBasis_mem_fuchsMatrixGroup 2 π (Fin.castAdd s 0)⟩
    have he₀_mem : e₀_val ∈ F := fun j ↦ by
      change stdBasis (1 + s) (Fin.castAdd s 0) (Fin.natAdd 1 j) = 0
      rw [stdBasis_apply, ite_eq_right_iff]
      intro h; exact absurd (congrArg Fin.val h) (by simp)
    let e₀ : F := ⟨e₀_val, he₀_mem⟩
    have hFb : F ≠ ⊥ := fun hbot ↦ by
      have hm : e₀_val ∈ F := he₀_mem
      rw [hbot, AddSubgroup.mem_bot] at hm
      have h0 := congrFun (congrArg Subtype.val hm) (Fin.castAdd s 0)
      simp [e₀_val] at h0
    have hSIFI : IsStronglyIFI G := isIFI_iff_isStronglyIFI_of_isAddTorsionFree.mp hIFI
    have htop_fi : IsFullyInvariant (⊤ : AddSubgroup G) := fun _ ↦ le_top
    have _ : Nontrivial G := hhom.1
    obtain ⟨eFT⟩ := hSIFI.2 F ⊤ hFfi hFb htop_fi top_ne_bot
    let eFG : F ≃+ G := eFT.trans AddSubgroup.topEquiv
    have hrank_eq : AddCommGroup.ratRank F = AddCommGroup.ratRank G := by
      rw [AddCommGroup.ratRank_def, AddCommGroup.ratRank_def]
      exact (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl ℚ ℚ)
        eFG.toIntLinearEquiv).finrank_eq
    have hrankF : AddCommGroup.ratRank F = 1 := by
      let eval0 : (Fin (1 + s) → ℚ) →ₗ[ℚ] ℚ :=
        { toFun := fun v ↦ v (Fin.castAdd s 0)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let φ : (ℚ ⊗[ℤ] F) →ₗ[ℚ] ℚ :=
        eval0.comp (LinearMap.liftBaseChange ℚ (G.subtype.comp F.subtype).toIntLinearMap)
      have hrep : ∀ z : ℚ ⊗[ℤ] F, z = φ z ⊗ₜ[ℤ] e₀ := fun z ↦ by
        induction z using TensorProduct.inductionOn with
        | tmul q x =>
          let q₀ : ℚ := x.1.1 (Fin.castAdd s 0)
          have hden0 : (q₀.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₀.den_nz
          have hmul : (q₀.den : ℤ) • x = q₀.num • e₀ := by
            apply Subtype.ext; apply Subtype.ext; ext m
            refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) m
            · have hi : i = 0 := Subsingleton.elim i 0
              subst hi
              simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
                e₀, e₀_val, stdBasis_apply, ↓reduceIte, mul_one]
              change (q₀.den : ℚ) * q₀ = (q₀.num : ℚ)
              rw [mul_comm, Rat.mul_den_eq_num]
            · simp only [AddSubgroup.coe_zsmul, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
                e₀, e₀_val, stdBasis_apply]
              rw [x.2 j, mul_zero, ite_eq_right_iff.mpr (fun h ↦
                absurd (congrArg Fin.val h) (by simp)), mul_zero]
          have hφ : φ (q ⊗ₜ[ℤ] x) = q * q₀ := by
            simp [φ, eval0, LinearMap.liftBaseChange_tmul, q₀]
          rw [hφ]
          calc q ⊗ₜ[ℤ] x = ((q₀.den : ℤ) • (q / (q₀.den : ℚ))) ⊗ₜ[ℤ] x := by
                rw [zsmul_eq_mul, Int.cast_natCast, mul_div_cancel₀ _ hden0]
            _ = (q / (q₀.den : ℚ)) ⊗ₜ[ℤ] ((q₀.den : ℤ) • x) := by rw [TensorProduct.smul_tmul]
            _ = (q / (q₀.den : ℚ)) ⊗ₜ[ℤ] (q₀.num • e₀) := by rw [hmul]
            _ = (q₀.num • (q / (q₀.den : ℚ))) ⊗ₜ[ℤ] e₀ := by
                rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
            _ = (q * q₀) ⊗ₜ[ℤ] e₀ := by
                congr 1
                rw [zsmul_eq_mul, mul_comm _ (q / _), div_mul_eq_mul_div, mul_div_assoc,
                  Rat.num_div_den]
        | add a b ha hb =>
          rw [map_add, TensorProduct.add_tmul]
          conv_lhs => rw [ha, hb]
      have hbij : Function.Bijective φ := by
        refine ⟨fun a b hab ↦ ?_, fun q ↦ ⟨q ⊗ₜ[ℤ] e₀, ?_⟩⟩
        · rw [hrep a, hrep b, hab]
        · simp [φ, eval0, LinearMap.liftBaseChange_tmul, e₀, e₀_val]
      let eLin : (ℚ ⊗[ℤ] F) ≃ₗ[ℚ] ℚ := LinearEquiv.ofBijective φ hbij
      rw [AddCommGroup.ratRank_def, eLin.finrank_eq, Module.finrank_self]
    omega

end RemarksAndCounterexamples

end Papers.arxiv_2307_16224
