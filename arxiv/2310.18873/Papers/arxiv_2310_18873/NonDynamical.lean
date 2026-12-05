module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Pintu Debnath and Sayan Goswami, "Combined exponential patterns in multiplicative IP* sets",
   arXiv:2310.18873 (v1), https://arxiv.org/abs/2310.18873. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.IPSet.Dynamical
public import Papers.arxiv_2310_18873.ExponentialPatterns

/-!
# Multiplicative `IP*` Sets Not Arising from Measurable Dynamics

This module formalizes Subsection 2.2 of Pintu Debnath and Sayan Goswami,
*"Combined exponential patterns in multiplicative $IP^{\star}$ sets"* (`arXiv:2310.18873v1`):

1. **Prime-power decomposition and `MIP*` surgery (`Set`)**:
   - Exponential image notation `Set.pnatPowImage n X` ($n^X = \{n^x : x \in X\}$, line 289) and
     disjoint prime-power decomposition $A = q^B \cup C$ (`Set.eq_pnatPowImage_union_diff`,
     lines 288–290).
   - Prime-power replacement theorem (`Set.IsInjMulIPStar.pnatPowImage_inter_union_diff` and
     `Set.IsMulIPStar.pnatPowImage_inter_union_diff`, lines 291–292): for any prime `q`, if `A` is
     an `MIP*` set with exponent pullback $B = \{m \in \mathbb{N}_+ : q^m \in A\}$ and complement
     $C = A \setminus q^{\mathbb{N}_+}$, and `D` is any additive `IP*`-set, then
     $q^{B \cap D} \cup C$ is an `MIP*` set.
2. **Prime-power quotient non-invariance (`Set`)**:
   - `Set.exists_isInjMulIPStar_subset_forall_not_leftPreimageSet_prime_pow` and
     `Set.exists_isMulIPStar_subset_forall_not_leftPreimageSet_prime_pow`: for every prime `q` and
     every `MIP*` set `B`, there exists an `MIP*` subset `A ⊆ B` such that for every `n : ℕ+`, the
     multiplicative quotient `Set.leftPreimageSet (q ^ (n : ℕ)) A = {m : ℕ+ | q ^ (n : ℕ) * m ∈ A}`
     ($A / q^n$) is not an `MIP*` set.
3. **Dynamical `MIP*` shift theorem (`Set`) and non-dynamical `MIP*` existence**:
   - `Set.exists_isDynamicalIPStar_subset_pnat_forall_leftPreimageSet`: specialization of
     Hindman--Strauss's self-shift theorem to `(ℕ+, *)`, proving that every dynamical `MIP*` set `B`
     contains a dynamical `MIP*` subset `C ⊆ B` such that `C / n` (and hence `B / n`) is dynamical
     `MIP*` for every `n ∈ C`.
   - `Set.exists_isInjMulIPStar_and_not_isDynamicalIPStar` and
     `Set.exists_isMulIPStar_and_not_isDynamicalIPStar`: existence of an `MIP*` set in `(ℕ+, *)`
     (both in the injective-sequence sense `IsInjMulIPStar` and in the unrestricted sense
     `IsMulIPStar`, with `1 ∈ A`) that is not a dynamical `MIP*` set across any probability-space
     universe `w`.
   - `Set.evenTwoValPNat` and `Set.isDynamicalIPStar_evenTwoValPNat`: explicit co-infinite
     dynamical `MIP*` benchmark `{n : ℕ+ | (n : ℕ).factorization 2 % 2 = 0}` arising from the
     `2`-adic parity-flip action of `(ℕ+, *)` on the two-point space `Bool`, with infinite
     complement (`Set.infinite_compl_evenTwoValPNat`).

## Main declarations

- `Set.pnatPowImage`, `Set.pnatPowImage_def`, `Set.mem_pnatPowImage_iff`,
  `Set.eq_pnatPowImage_union_diff`, `Set.disjoint_pnatPowImage_diff`.
- `Set.IsInjMulIPStar.pnatPowImage_inter_union_diff`,
  `Set.IsMulIPStar.pnatPowImage_inter_union_diff`.
- `Set.exists_isInjMulIPStar_subset_forall_not_leftPreimageSet_prime_pow`,
  `Set.exists_isMulIPStar_subset_forall_not_leftPreimageSet_prime_pow`.
- `Set.exists_isDynamicalIPStar_subset_pnat_forall_leftPreimageSet`.
- `Set.exists_isInjMulIPStar_and_not_isDynamicalIPStar`,
  `Set.exists_isMulIPStar_and_not_isDynamicalIPStar`.
- `Set.evenTwoValPNat`, `Set.isDynamicalIPStar_evenTwoValPNat`,
  `Set.infinite_compl_evenTwoValPNat`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.18873v1`):
- Lines 287–292 (`n^X` notation and `q^{B ∩ D} ∪ C` preservation): `Set.pnatPowImage`,
  `Set.eq_pnatPowImage_union_diff`, `Set.disjoint_pnatPowImage_diff`,
  `Set.IsInjMulIPStar.pnatPowImage_inter_union_diff`,
  `Set.IsMulIPStar.pnatPowImage_inter_union_diff`.
- `\label{ess}` (Lemma 2.1, lines 293–315):
  `Set.exists_isInjMulIPStar_subset_forall_not_leftPreimageSet_prime_pow`,
  `Set.exists_isMulIPStar_subset_forall_not_leftPreimageSet_prime_pow`.
- Definition 2.2 (lines 319–324): `Set.IsDynamicalIPStar` (`PaperLib`).
- `\label{cite}` (Theorem 2.3, lines 328–337):
  `Set.exists_isDynamicalIPStar_subset_pnat_forall_leftPreimageSet`.
- Theorem 2.4 (lines 340–356):
  `Set.exists_isInjMulIPStar_and_not_isDynamicalIPStar`,
  `Set.exists_isMulIPStar_and_not_isDynamicalIPStar`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal Finset

namespace Papers.arxiv_2310_18873

/-! ### 1. Exponential image `n ^ X` and prime-power `MIP*` surgery -/

section PrimePowerSurgery

/-- Exponential image `n ^ X = {n ^ (x : ℕ) : ℕ+ | x ∈ X}` for `n : ℕ+` and `X : Set ℕ+`. -/
def pnatPowImage (n : ℕ+) (X : Set ℕ+) : Set ℕ+ :=
  (fun x : ℕ+ ↦ n ^ (x : ℕ)) '' X

/-- Definitional equality for `Set.pnatPowImage`. -/
theorem pnatPowImage_def (n : ℕ+) (X : Set ℕ+) :
    pnatPowImage n X = (fun x : ℕ+ ↦ n ^ (x : ℕ)) '' X := rfl

/-- Membership characterization for `Set.pnatPowImage`. -/
@[simp, grind =] theorem mem_pnatPowImage_iff {n y : ℕ+} {X : Set ℕ+} :
    y ∈ pnatPowImage n X ↔ ∃ x ∈ X, n ^ (x : ℕ) = y := Iff.rfl

/-- For `q ≥ 2`, `x ↦ q ^ (x : ℕ)` on `ℕ+` is injective. -/
theorem pnat_pow_right_injective {q : ℕ+} (hq : (2 : ℕ+) ≤ q) :
    Function.Injective (fun x : ℕ+ ↦ q ^ (x : ℕ)) := by
  intro x₁ x₂ h
  have hnat : (q : ℕ) ^ (x₁ : ℕ) = (q : ℕ) ^ (x₂ : ℕ) := by
    simpa only [PNat.pow_coe] using congrArg PNat.val h
  exact PNat.coe_inj.mp (Nat.pow_right_injective hq hnat)

/-- Disjoint decomposition `A = q ^ {m | q ^ m ∈ A} ∪ (A \ q ^ univ)` of any `A : Set ℕ+`. -/
theorem eq_pnatPowImage_union_diff (q : ℕ+) (A : Set ℕ+) :
    A = pnatPowImage q {m : ℕ+ | q ^ (m : ℕ) ∈ A} ∪ (A \ pnatPowImage q Set.univ) := by
  ext y
  simp only [Set.mem_union, mem_pnatPowImage_iff, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_univ,
    true_and]
  constructor
  · intro hyA
    by_cases hex : ∃ m : ℕ+, q ^ (m : ℕ) = y
    · obtain ⟨m, rfl⟩ := hex
      exact Or.inl ⟨m, hyA, rfl⟩
    · exact Or.inr ⟨hyA, hex⟩
  · rintro (⟨m, hmA, rfl⟩ | ⟨hyA, -⟩) <;> exact ‹_›

/-- Disjointness of `pnatPowImage q X` and `A \ pnatPowImage q Set.univ`. -/
theorem disjoint_pnatPowImage_diff (q : ℕ+) (X A : Set ℕ+) :
    Disjoint (pnatPowImage q X) (A \ pnatPowImage q Set.univ) := by
  rw [Set.disjoint_left]
  rintro y ⟨x, -, rfl⟩ ⟨-, hnot⟩
  exact hnot ⟨x, Set.mem_univ x, rfl⟩

private lemma exists_prime_dvd_ne_of_not_pow {q m : ℕ} (hq : Nat.Prime q) (hm : 2 ≤ m)
    (hnot : ∀ e : ℕ+, q ^ (e : ℕ) ≠ m) :
    ∃ p : ℕ, Nat.Prime p ∧ p ≠ q ∧ p ∣ m := by
  have hm_or : ∀ k : ℕ, (∃ e : ℕ, k = q ^ e) ∨ (∃ p : ℕ, Nat.Prime p ∧ p ≠ q ∧ p ∣ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases lt_or_ge k 2 with hk2 | hk2
      · rcases k with _ | _ | k
        · right
          by_cases hq2 : q = 2
          · subst hq2
            exact ⟨3, by decide, by decide, dvd_zero 3⟩
          · exact ⟨2, Nat.prime_two, Ne.symm hq2, dvd_zero 2⟩
        · exact Or.inl ⟨0, rfl⟩
        · omega
      · have hp_prime : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
        have hp_dvd : k.minFac ∣ k := Nat.minFac_dvd k
        by_cases hpq : k.minFac = q
        · have hq_dvd : q ∣ k := hpq ▸ hp_dvd
          obtain ⟨k', rfl⟩ := hq_dvd
          have hk'_pos : 0 < k' := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk2
          have hk'_lt : k' < q * k' := by
            have hq_ge2 := hq.two_le
            nlinarith
          rcases ih k' hk'_lt with ⟨e, rfl⟩ | ⟨r, hr_prime, hr_ne, hr_dvd⟩
          · exact Or.inl ⟨e + 1, by rw [pow_succ']⟩
          · exact Or.inr ⟨r, hr_prime, hr_ne, dvd_mul_of_dvd_right hr_dvd q⟩
        · exact Or.inr ⟨k.minFac, hp_prime, hpq, hp_dvd⟩
  rcases hm_or m with ⟨e, rfl⟩ | hfound
  · rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he_pos
    · rw [pow_zero] at hm
      omega
    · exact False.elim (hnot ⟨e, he_pos⟩ rfl)
  · exact hfound

/-- If `q` is prime, `A : Set ℕ+` is an injective-sequence multiplicative `IP*`-set, and
`D : Set ℕ+` is an additive `IP*`-set, then replacing the `q`-power part of `A` by
`pnatPowImage q ({m | q ^ (m : ℕ) ∈ A} ∩ D)` preserves `IsInjMulIPStar`. -/
theorem IsInjMulIPStar.pnatPowImage_inter_union_diff {q : ℕ+} (hq : Nat.Prime (q : ℕ))
    {A D : Set ℕ+} (hA : A.IsInjMulIPStar) (hD : D.IsIPStar) :
    (pnatPowImage q ({m : ℕ+ | q ^ (m : ℕ) ∈ A} ∩ D) ∪
      (A \ pnatPowImage q Set.univ)).IsInjMulIPStar := by
  have hq_ge2 : (2 : ℕ+) ≤ q := hq.two_le
  let B : Set ℕ+ := {m : ℕ+ | q ^ (m : ℕ) ∈ A}
  have hBD : (B ∩ D).IsIPStar := (IsInjMulIPStar.isIPStar_pow_right hA hq_ge2).inter hD
  rw [Set.isInjMulIPStar_iff]
  intro S hS
  obtain ⟨x, hstrict, hx_ge2, hxS⟩ := Set.isInjMulIPSet_iff_exists_strictMono.mp hS
  let Qidx : Set ℕ := {k : ℕ | x.get k ∈ pnatPowImage q Set.univ}
  by_cases hQinf : Qidx.Infinite
  · let emb : ℕ ↪ Qidx := Set.Infinite.natEmbedding Qidx hQinf
    let φ : ℕ ↪ ℕ := emb.trans (Function.Embedding.subtype _)
    have hexp : ∀ k : ℕ, ∃ e : ℕ+, q ^ (e : ℕ) = x.get (φ k) := by
      intro k
      obtain ⟨e, -, he⟩ := (emb k).2
      exact ⟨e, he⟩
    choose e he using hexp
    let eStream : Stream' ℕ+ := e
    obtain ⟨m, hmBD, hmFS⟩ :=
      hBD (B := {u : ℕ+ | Hindman.FS eStream u}) ⟨eStream, fun _ hu ↦ hu⟩
    obtain ⟨K, hKne, hKsum⟩ := Hindman.fs_pnat_iff_exists_finsetSum.mp hmFS
    have hFP : Hindman.FP x (q ^ (m : ℕ)) := by
      refine Hindman.fp_pnat_iff_exists_finsetProd.mpr ⟨K.map φ, hKne.map, ?_⟩
      rw [PNat.pow_coe, ← hKsum, Finset.prod_map]
      change ∏ k ∈ K, (x.get (φ k) : ℕ) = (q : ℕ) ^ (∑ k ∈ K, (e k : ℕ))
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [← he k, PNat.pow_coe]
    exact ⟨q ^ (m : ℕ), Or.inl ⟨m, hmBD, rfl⟩, hxS _ hFP⟩
  · have hQfin : Qidx.Finite := Set.not_infinite.mp hQinf
    let Fset : Finset ℕ := hQfin.toFinset
    let M : ℕ := if hne : Fset.Nonempty then Fset.max' hne + 1 else 0
    let y : Stream' ℕ+ := x.drop M
    have hy_strict : StrictMono y := fun i j hij ↦ by
      change x.get (i + M) < x.get (j + M)
      exact hstrict (Nat.add_lt_add_right hij M)
    have hy_not_qpow : ∀ k : ℕ, y.get k ∉ pnatPowImage q Set.univ := by
      intro k hk
      have hk_mem : k + M ∈ Fset := hQfin.mem_toFinset.mpr hk
      by_cases hne : Fset.Nonempty
      · have hle : k + M ≤ Fset.max' hne := Finset.le_max' Fset (k + M) hk_mem
        have hM : M = Fset.max' hne + 1 := by simp [M, hne]
        omega
      · exact hne ⟨k + M, hk_mem⟩
    obtain ⟨w, hwA, hwFP⟩ := Set.isInjMulIPStar_iff_forall_inj_fp.mp hA y hy_strict.injective
    obtain ⟨K, hKne, hKprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hwFP
    obtain ⟨k₀, hk₀⟩ := hKne
    have hk₀_ge2 : 2 ≤ (y.get k₀ : ℕ) := hx_ge2 (k₀ + M)
    have hk₀_no_pow : ∀ e : ℕ+, (q : ℕ) ^ (e : ℕ) ≠ (y.get k₀ : ℕ) := by
      intro e he
      apply hy_not_qpow k₀
      refine ⟨e, Set.mem_univ e, PNat.coe_inj.mp ?_⟩
      simpa only [PNat.pow_coe] using he
    obtain ⟨p, hp_prime, hp_ne_q, hp_dvd_yk₀⟩ :=
      exists_prime_dvd_ne_of_not_pow hq hk₀_ge2 hk₀_no_pow
    have hp_dvd_w : p ∣ (w : ℕ) := by
      rw [← hKprod]
      exact dvd_trans hp_dvd_yk₀ (Finset.dvd_prod_of_mem _ hk₀)
    have hw_not_qpow : w ∉ pnatPowImage q Set.univ := by
      rintro ⟨e, -, rfl⟩
      rw [PNat.pow_coe] at hp_dvd_w
      have hp_dvd_q : p ∣ (q : ℕ) := hp_prime.dvd_of_dvd_pow hp_dvd_w
      rcases hq.eq_one_or_self_of_dvd p hp_dvd_q with rfl | hpq
      · exact hp_prime.ne_one rfl
      · exact hp_ne_q hpq
    have hw_FP_x : Hindman.FP x w := Hindman.FP_drop_subset_FP x M hwFP
    exact ⟨w, Or.inr ⟨hwA, hw_not_qpow⟩, hxS w hw_FP_x⟩

/-- Unrestricted `IsMulIPStar` version of `pnatPowImage_inter_union_diff`: when `A.IsMulIPStar`
(so `1 ∈ A \ pnatPowImage q Set.univ` for prime `q`), `q ^ (B ∩ D) ∪ C` also satisfies
`IsMulIPStar`. -/
theorem IsMulIPStar.pnatPowImage_inter_union_diff {q : ℕ+} (hq : Nat.Prime (q : ℕ))
    {A D : Set ℕ+} (hA : A.IsMulIPStar) (hD : D.IsIPStar) :
    (pnatPowImage q ({m : ℕ+ | q ^ (m : ℕ) ∈ A} ∩ D) ∪
      (A \ pnatPowImage q Set.univ)).IsMulIPStar := by
  obtain ⟨hA_inj, h1A⟩ := Set.isMulIPStar_pnat_iff_isInjMulIPStar.mp hA
  refine Set.isMulIPStar_pnat_iff_isInjMulIPStar.mpr
    ⟨IsInjMulIPStar.pnatPowImage_inter_union_diff hq hA_inj hD, Or.inr ⟨h1A, ?_⟩⟩
  rintro ⟨x, -, hx⟩
  have hx' : q ^ (x : ℕ) = 1 := hx
  have hge : (q : ℕ) ≤ ((q ^ (x : ℕ) : ℕ+) : ℕ) := by
    rw [PNat.pow_coe]
    exact Nat.le_self_pow x.pos.ne' (q : ℕ)
  rw [hx', PNat.one_coe] at hge
  have := hq.two_le
  omega

end PrimePowerSurgery

/-! ### 2. Prime-power quotient non-invariance -/

section PrimePowerQuotientLemma

/-- Given any prime `q : ℕ+` and any injective-sequence multiplicative `IP*`-set `B : Set ℕ+`,
there exists an injective-sequence multiplicative `IP*`-set `A ⊆ B` such that for every `n : ℕ+`,
the multiplicative quotient `Set.leftPreimageSet (q ^ (n : ℕ)) A = {m : ℕ+ | q ^ (n : ℕ) * m ∈ A}`
is not an injective-sequence multiplicative `IP*`-set. -/
theorem exists_isInjMulIPStar_subset_forall_not_leftPreimageSet_prime_pow
    {q : ℕ+} (hq : Nat.Prime (q : ℕ)) {B : Set ℕ+} (hB : B.IsInjMulIPStar) :
    ∃ A : Set ℕ+, A ⊆ B ∧ A.IsInjMulIPStar ∧
      ∀ n : ℕ+, ¬ (Set.leftPreimageSet (q ^ (n : ℕ)) A).IsInjMulIPStar := by
  have hq_ge2 : (2 : ℕ+) ≤ q := hq.two_le
  obtain ⟨F, hF_ip, hF_no_shift⟩ := Set.exists_isIPStar_forall_not_isIPStar_leftAddPreimageSet
  let C : Set ℕ+ := {m : ℕ+ | q ^ (m : ℕ) ∈ B}
  let E : Set ℕ+ := C ∩ F
  let D : Set ℕ+ := B \ pnatPowImage q Set.univ
  let A : Set ℕ+ := pnatPowImage q E ∪ D
  have hA_sub : A ⊆ B := by
    rintro y (⟨m, ⟨hmB, -⟩, rfl⟩ | ⟨hyB, -⟩)
    · exact hmB
    · exact hyB
  have hA_star : A.IsInjMulIPStar := IsInjMulIPStar.pnatPowImage_inter_union_diff hq hB hF_ip
  refine ⟨A, hA_sub, hA_star, fun n hn_star ↦ ?_⟩
  have hG_ip : ({m : ℕ+ | q ^ (m : ℕ) ∈ Set.leftPreimageSet (q ^ (n : ℕ)) A}).IsIPStar :=
    IsInjMulIPStar.isIPStar_pow_right hn_star hq_ge2
  have hG_eq : {m : ℕ+ | q ^ (m : ℕ) ∈ Set.leftPreimageSet (q ^ (n : ℕ)) A} =
      Set.leftAddPreimageSet n E := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_leftPreimageSet_iff, Set.mem_leftAddPreimageSet_iff]
    have hpow_mul : q ^ (n : ℕ) * q ^ (m : ℕ) = q ^ ((n + m : ℕ+) : ℕ) := by
      apply PNat.coe_inj.mp
      rw [PNat.mul_coe, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.add_coe, ← pow_add]
    rw [hpow_mul]
    constructor
    · rintro (⟨x, hxE, hqx⟩ | ⟨-, hnot⟩)
      · have hxeq : x = n + m := pnat_pow_right_injective hq_ge2 hqx
        rwa [← hxeq]
      · exact False.elim (hnot ⟨n + m, Set.mem_univ _, rfl⟩)
    · intro hnm
      exact Or.inl ⟨n + m, hnm, rfl⟩
  rw [hG_eq] at hG_ip
  have hshiftF : (Set.leftAddPreimageSet n F).IsIPStar :=
    hG_ip.mono fun m hm ↦ hm.2
  exact hF_no_shift n hshiftF

/-- Unrestricted `IsMulIPStar` counterpart: given any prime `q : ℕ+` and any unrestricted
multiplicative `IP*`-set `B : Set ℕ+`, there exists an unrestricted multiplicative `IP*`-set
`A ⊆ B` such that for every `n : ℕ+`, `Set.leftPreimageSet (q ^ (n : ℕ)) A` is neither
`IsInjMulIPStar` nor `IsMulIPStar`. -/
theorem exists_isMulIPStar_subset_forall_not_leftPreimageSet_prime_pow
    {q : ℕ+} (hq : Nat.Prime (q : ℕ)) {B : Set ℕ+} (hB : B.IsMulIPStar) :
    ∃ A : Set ℕ+, A ⊆ B ∧ A.IsMulIPStar ∧
      ∀ n : ℕ+, ¬ (Set.leftPreimageSet (q ^ (n : ℕ)) A).IsInjMulIPStar ∧
        ¬ (Set.leftPreimageSet (q ^ (n : ℕ)) A).IsMulIPStar := by
  have hq_ge2 : (2 : ℕ+) ≤ q := hq.two_le
  obtain ⟨F, hF_ip, hF_no_shift⟩ := Set.exists_isIPStar_forall_not_isIPStar_leftAddPreimageSet
  let C : Set ℕ+ := {m : ℕ+ | q ^ (m : ℕ) ∈ B}
  let E : Set ℕ+ := C ∩ F
  let D : Set ℕ+ := B \ pnatPowImage q Set.univ
  let A : Set ℕ+ := pnatPowImage q E ∪ D
  have hA_sub : A ⊆ B := by
    rintro y (⟨m, ⟨hmB, -⟩, rfl⟩ | ⟨hyB, -⟩)
    · exact hmB
    · exact hyB
  have hA_star : A.IsMulIPStar := IsMulIPStar.pnatPowImage_inter_union_diff hq hB hF_ip
  refine ⟨A, hA_sub, hA_star, fun n ↦ ?_⟩
  have hnot_inj : ¬ (Set.leftPreimageSet (q ^ (n : ℕ)) A).IsInjMulIPStar := by
    intro hn_star
    have hG_ip : ({m : ℕ+ | q ^ (m : ℕ) ∈ Set.leftPreimageSet (q ^ (n : ℕ)) A}).IsIPStar :=
      IsInjMulIPStar.isIPStar_pow_right hn_star hq_ge2
    have hG_sub : {m : ℕ+ | q ^ (m : ℕ) ∈ Set.leftPreimageSet (q ^ (n : ℕ)) A} ⊆
        Set.leftAddPreimageSet n F := by
      intro m hm
      simp only [Set.mem_ofPred_eq, Set.mem_leftPreimageSet_iff] at hm
      have hpow_mul : q ^ (n : ℕ) * q ^ (m : ℕ) = q ^ ((n + m : ℕ+) : ℕ) := by
        apply PNat.coe_inj.mp
        rw [PNat.mul_coe, PNat.pow_coe, PNat.pow_coe, PNat.pow_coe, PNat.add_coe, ← pow_add]
      rw [hpow_mul] at hm
      rcases hm with ⟨x, hxE, hqx⟩ | ⟨-, hnot⟩
      · have hxeq : x = n + m := pnat_pow_right_injective hq_ge2 hqx
        exact (hxeq ▸ hxE).2
      · exact False.elim (hnot ⟨n + m, Set.mem_univ _, rfl⟩)
    exact hF_no_shift n (hG_ip.mono hG_sub)
  exact ⟨hnot_inj, fun hmul ↦ hnot_inj hmul.isInjMulIPStar⟩

end PrimePowerQuotientLemma

/-! ### 3. Dynamical shift closure on `(ℕ+, *)` and existence of a non-dynamical `MIP*` set -/

section NonDynamicalMain

/-- Specialization of Hindman--Strauss's self-shift theorem to `(ℕ+, *)`: for every dynamical
`MIP*` set `B : Set ℕ+` (in probability-space universe `w`), there exists a dynamical `MIP*` subset
`C ⊆ B` such that for every `n ∈ C`, both `Set.leftPreimageSet n C` (`C / n`) and
`Set.leftPreimageSet n B` (`B / n`) are dynamical `MIP*` sets. -/
theorem exists_isDynamicalIPStar_subset_pnat_forall_leftPreimageSet.{w} {B : Set ℕ+}
    (hB : Set.IsDynamicalIPStar.{w, 0} B) :
    ∃ C : Set ℕ+, C ⊆ B ∧ Set.IsDynamicalIPStar.{w, 0} C ∧
      ∀ n ∈ C, Set.IsDynamicalIPStar.{w, 0} (Set.leftPreimageSet n C) ∧
        Set.IsDynamicalIPStar.{w, 0} (Set.leftPreimageSet n B) := by
  obtain ⟨C, hCB, hC, hshifts⟩ := hB.exists_subset_forall_leftPreimageSet
  exact ⟨C, hCB, hC, fun n hn ↦ ⟨hshifts n hn, (hshifts n hn).mono fun m hm ↦ hCB hm⟩⟩

/-- Existence of an unrestricted multiplicative `IP*`-set `A : Set ℕ+` (which satisfies `1 ∈ A` and
`A.IsInjMulIPStar`) that is **not** a dynamical `MIP*` set in `(ℕ+, *)` across any
probability-space universe `w`. -/
theorem exists_isMulIPStar_and_not_isDynamicalIPStar.{w} :
    ∃ A : Set ℕ+, A.IsMulIPStar ∧ ¬ Set.IsDynamicalIPStar.{w, 0} A := by
  let q2 : ℕ+ := ⟨2, by decide⟩
  obtain ⟨A, -, hA_mul, hA_no_pow⟩ :=
    exists_isMulIPStar_subset_forall_not_leftPreimageSet_prime_pow
      (q := q2) Nat.prime_two Set.isMulIPStar_univ
  refine ⟨A, hA_mul, fun hA_dyn ↦ ?_⟩
  let F : Set ℕ+ := {n : ℕ+ | Set.IsDynamicalIPStar.{w, 0} (Set.leftPreimageSet n A)}
  have hF_dyn : Set.IsDynamicalIPStar.{w, 0} F := hA_dyn.isDynamicalIPStar_setOf_leftPreimageSet
  have hF_inj : F.IsInjMulIPStar := hF_dyn.isInjMulIPStar
  let powSeq : Stream' ℕ+ := fun k ↦ q2 ^ (k + 1)
  have hpow_strict : StrictMono powSeq := by
    intro i j hij
    change ((q2 ^ (i + 1) : ℕ+) : ℕ) < ((q2 ^ (j + 1) : ℕ+) : ℕ)
    rw [PNat.pow_coe, PNat.pow_coe]
    exact Nat.pow_lt_pow_right (by decide : 1 < (q2 : ℕ)) (Nat.add_lt_add_right hij 1)
  obtain ⟨w0, hwF, hwFP⟩ :=
    Set.isInjMulIPStar_iff_forall_inj_fp.mp hF_inj powSeq hpow_strict.injective
  obtain ⟨K, hKne, hKprod⟩ := Hindman.fp_pnat_iff_exists_finsetProd.mp hwFP
  have hsum_pos : 0 < ∑ k ∈ K, (k + 1) := by
    obtain ⟨k₀, hk₀⟩ := hKne
    exact lt_of_lt_of_le (Nat.succ_pos k₀)
      (Finset.single_le_sum (f := fun k ↦ k + 1) (fun _ _ ↦ Nat.zero_le _) hk₀)
  let m : ℕ+ := ⟨∑ k ∈ K, (k + 1), hsum_pos⟩
  have hqm : q2 ^ (m : ℕ) = w0 := by
    apply PNat.coe_inj.mp
    rw [PNat.pow_coe, ← hKprod]
    change (q2 : ℕ) ^ (∑ k ∈ K, (k + 1)) = ∏ k ∈ K, ((q2 ^ (k + 1) : ℕ+) : ℕ)
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [PNat.pow_coe]
  rw [← hqm] at hwF
  exact (hA_no_pow m).1 hwF.isInjMulIPStar

/-- Existence of an injective-sequence multiplicative `IP*`-set `A : Set ℕ+` that is **not** a
dynamical `MIP*` set in `(ℕ+, *)` across any probability-space universe `w`. -/
theorem exists_isInjMulIPStar_and_not_isDynamicalIPStar.{w} :
    ∃ A : Set ℕ+, A.IsInjMulIPStar ∧ ¬ Set.IsDynamicalIPStar.{w, 0} A := by
  obtain ⟨A, hA_mul, hA_not_dyn⟩ := exists_isMulIPStar_and_not_isDynamicalIPStar.{w}
  exact ⟨A, hA_mul.isInjMulIPStar, hA_not_dyn⟩

/-! ### 4. Concrete co-infinite dynamical `MIP*` benchmark -/

/-- The subset `{n : ℕ+ | (n : ℕ).factorization 2 % 2 = 0}` of positive integers whose `2`-adic
valuation is even. -/
def evenTwoValPNat : Set ℕ+ :=
  {n : ℕ+ | (n : ℕ).factorization 2 % 2 = 0}

/-- Definitional equality for `Set.evenTwoValPNat`. -/
theorem evenTwoValPNat_def :
    evenTwoValPNat = {n : ℕ+ | (n : ℕ).factorization 2 % 2 = 0} := rfl

/-- Membership characterization for `Set.evenTwoValPNat`. -/
@[simp, grind =] theorem mem_evenTwoValPNat_iff {n : ℕ+} :
    n ∈ evenTwoValPNat ↔ (n : ℕ).factorization 2 % 2 = 0 := Iff.rfl

private def twoValParity (n : ℕ+) : Bool :=
  decide ((n : ℕ).factorization 2 % 2 = 1)

private lemma twoValParity_mul (m n : ℕ+) :
    twoValParity (m * n) = xor (twoValParity m) (twoValParity n) := by
  dsimp only [twoValParity]
  rw [PNat.mul_coe, Nat.factorization_mul m.ne_zero n.ne_zero, Finsupp.add_apply]
  have hm := Nat.mod_two_eq_zero_or_one ((m : ℕ).factorization 2)
  have hn := Nat.mod_two_eq_zero_or_one ((n : ℕ).factorization 2)
  rcases hm with hm0 | hm1 <;> rcases hn with hn0 | hn1
  · have hsum : ((m : ℕ).factorization 2 + (n : ℕ).factorization 2) % 2 = 0 := by omega
    simp [hm0, hn0, hsum]
  · have hsum : ((m : ℕ).factorization 2 + (n : ℕ).factorization 2) % 2 = 1 := by omega
    simp [hm0, hn1, hsum]
  · have hsum : ((m : ℕ).factorization 2 + (n : ℕ).factorization 2) % 2 = 1 := by omega
    simp [hm1, hn0, hsum]
  · have hsum : ((m : ℕ).factorization 2 + (n : ℕ).factorization 2) % 2 = 0 := by omega
    simp [hm1, hn1, hsum]

/-- `Set.evenTwoValPNat` is a dynamical `MIP*` set across every probability-space universe `w`,
realized by the `2`-adic parity-flip action on the uniform two-point finite measure space `Bool`. -/
theorem isDynamicalIPStar_evenTwoValPNat.{w} :
    Set.IsDynamicalIPStar.{w, 0} evenTwoValPNat := by
  rw [Set.isDynamicalIPStar_iff_zero]
  rw [Set.isDynamicalIPStar_iff_exists_isFiniteMeasure]
  let ν : Measure Bool := Measure.dirac false + Measure.dirac true
  have hfin : IsFiniteMeasure ν := inferInstance
  let T : ℕ+ → Bool → Bool := fun n b ↦ b != twoValParity n
  have hT_meas : ∀ n : ℕ+, Measurable (T n) := fun _ ↦ measurable_of_finite _
  have hT_mp : ∀ n : ℕ+, MeasurePreserving (T n) ν ν := by
    intro n
    refine ⟨hT_meas n, ?_⟩
    dsimp only [ν]
    rw [Measure.map_add _ _ (hT_meas n), Measure.map_dirac' (hT_meas n),
      Measure.map_dirac' (hT_meas n)]
    dsimp only [T]
    rcases hpar : twoValParity n with _ | _
    · rfl
    · exact add_comm _ _
  have hT_act : ∀ (m n : ℕ+) (b : Bool), T (m * n) b = T m (T n b) := by
    intro m n b
    dsimp only [T]
    rw [twoValParity_mul]
    cases b <;> cases twoValParity m <;> cases twoValParity n <;> rfl
  refine ⟨Bool, inferInstance, ν, hfin, T, hT_mp, hT_act, {false},
    measurableSet_singleton false, ?_, ?_⟩
  · simp [ν]
  · intro n hn
    rw [Set.mem_ofPred_eq] at hn
    rw [mem_evenTwoValPNat_iff]
    by_contra hodd
    have h1 : (n : ℕ).factorization 2 % 2 = 1 := by omega
    have hpar : twoValParity n = true := decide_eq_true h1
    have hempty : ({false} : Set Bool) ∩ T n ⁻¹' {false} = ∅ := by
      ext b
      simp [T, hpar]
    rw [hempty, measure_empty] at hn
    exact hn rfl

/-- The complement `evenTwoValPNatᶜ` in `ℕ+` is infinite (containing `2 ^ (2 * k + 1)` for every
`k : ℕ`), certifying that `evenTwoValPNat` is a non-trivial co-infinite dynamical `MIP*` set. -/
theorem infinite_compl_evenTwoValPNat : (evenTwoValPNatᶜ : Set ℕ+).Infinite := by
  refine Set.infinite_of_not_bddAbove fun ⟨B, hB⟩ ↦ ?_
  let k : ℕ := (B : ℕ)
  let x : ℕ+ := ⟨2 ^ (2 * k + 1), Nat.pos_of_ne_zero (by positivity)⟩
  have hx_mem : x ∈ (evenTwoValPNatᶜ : Set ℕ+) := by
    rw [Set.mem_compl_iff, mem_evenTwoValPNat_iff]
    change (2 ^ (2 * k + 1)).factorization 2 % 2 ≠ 0
    rw [Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
    omega
  have hle : 2 ^ (2 * k + 1) ≤ k := hB hx_mem
  have hlt : k < 2 ^ (2 * k + 1) :=
    lt_of_le_of_lt (by omega : k ≤ 2 * k + 1) Nat.lt_two_pow_self
  omega

end NonDynamicalMain

end Papers.arxiv_2310_18873
