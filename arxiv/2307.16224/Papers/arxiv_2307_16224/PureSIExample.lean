module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey R. Chekhlov, Peter V. Danchev, "On
   Abelian Groups Having Isomorphic Proper Strongly Invariant Subgroups", arXiv:2307.16224,
   https://arxiv.org/abs/2307.16224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16224.FuchsNonPureAndRanks
public import Papers.arxiv_2307_16224.SplittingISI

import Mathlib.Algebra.Module.Injective
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.SetTheory.Cardinal.Ordinal

/-!
# Non-Summand Pure Strongly Invariant Subgroups (Subsection 2.1, Example `\label{pure}`)

This module formalizes Example `\label{pure}` (`main.tex:439-445`) from Subsection 2.1 of Chekhlov
and Danchev (`arXiv:2307.16224`):

1. **Erratum witness (`rankOneAmalgam`, `isCompl_right_rankOneAmalgam`)**: the rank-$2$
   amalgamation $\langle A \oplus B, p^{-1}(a + b) \rangle$ constructed in `main.tex:442-445`
   (for rank-$1$ subgroups $A, B \le \mathbb{Q}$ with $a \in A \setminus pA$,
   $b \in B \setminus pB$, and $\tau(A) \le \tau(B)$) always splits over $\{0\} \times B$, because
   $\tau_A(a) \le \tau_B(b)$ yields an integer $M' \equiv 1 \pmod p$ sending $a$ into $B$ and
   every element of $A$ into $B$ under $x \mapsto M'(b/a) x$.
2. **Valid construction (`padicPullbackGroup`, `exists_isISI_pure_siSubgroup_not_summand`)**:
   pulling back an unliftable homomorphism $\varphi : \mathbb{Z}^{\mathbb{N}} \to
   \mathbb{Q}_2 / \mathbb{Z}_2$ along $\mathbb{Q} \to \mathbb{Q}_2 / \mathbb{Z}_2$ produces a
   torsion-free ISI-group $G_\varphi$ sitting in a non-split exact sequence
   $0 \to \mathbb{Z}_{(2)} \to G_\varphi \to \mathbb{Z}^{\mathbb{N}} \to 0$, whose unique proper
   non-zero strongly invariant subgroup $\mathbb{Z}_{(2)}$ is pure yet not a direct summand.

## Source correspondence

- `main.tex` (`arXiv:2307.16224`):
  - Subsection 2.1, Example `\label{pure}` (L439–445): `rankOneAmalgam`,
    `isCompl_right_rankOneAmalgam`, `padicPullbackGroup`,
    `exists_isISI_pure_siSubgroup_not_summand`

## Formalization Notes

- In Subsection 2.1 (`main.tex:442-445`), the proof of Example `\label{pure}` claims that $\{0\}
  \times B$ is not a direct summand of $\langle A \oplus B, p^{-1}(a + b) \rangle$. In fact,
  $\{0\} \times B$ always has a complementary summand (`isCompl_right_rankOneAmalgam`). The
  headline claim holds via `padicPullbackGroup` (`exists_isISI_pure_siSubgroup_not_summand`).
-/

public section

namespace Papers.arxiv_2307_16224

section RankOneAmalgamErratum

/-- The rank-$2$ amalgamation $\langle A \oplus B, p^{-1}(a + b) \rangle \le \mathbb{Q} \times
\mathbb{Q}$ from the proof of Example `\label{pure}` (`main.tex:443`). -/
@[expose] def rankOneAmalgam (p : ℕ) (A B : AddSubgroup ℚ) (a b : ℚ) :
    AddSubgroup (ℚ × ℚ) :=
  AddSubgroup.closure
    ({z : ℚ × ℚ | z.1 ∈ A ∧ z.2 = 0} ∪ {z : ℚ × ℚ | z.1 = 0 ∧ z.2 ∈ B} ∪
      {((p : ℚ)⁻¹ * a, (p : ℚ)⁻¹ * b)})

/-- Definitional formula for `rankOneAmalgam`. -/
theorem rankOneAmalgam_def (p : ℕ) (A B : AddSubgroup ℚ) (a b : ℚ) :
    rankOneAmalgam p A B a b = AddSubgroup.closure
      ({z : ℚ × ℚ | z.1 ∈ A ∧ z.2 = 0} ∪ {z : ℚ × ℚ | z.1 = 0 ∧ z.2 ∈ B} ∪
        {((p : ℚ)⁻¹ * a, (p : ℚ)⁻¹ * b)}) :=
  rfl

/-- The second summand copy $\{0\} \times B$ inside `rankOneAmalgam p A B a b`. -/
@[expose] def rankOneAmalgamRight (p : ℕ) (A B : AddSubgroup ℚ) (a b : ℚ) :
    AddSubgroup (rankOneAmalgam p A B a b) :=
  AddSubgroup.comap (rankOneAmalgam p A B a b).subtype (B.map (AddMonoidHom.inr ℚ ℚ))

/-- Definitional formula for `rankOneAmalgamRight`. -/
theorem rankOneAmalgamRight_def (p : ℕ) (A B : AddSubgroup ℚ) (a b : ℚ) :
    rankOneAmalgamRight p A B a b =
      AddSubgroup.comap (rankOneAmalgam p A B a b).subtype (B.map (AddMonoidHom.inr ℚ ℚ)) :=
  rfl

private def rankOneAmalgamSubgroup (p : ℕ) (A B : AddSubgroup ℚ) (a₀ b₀ : ℚ) :
    AddSubgroup (ℚ × ℚ) where
  carrier := {z : ℚ × ℚ | ∃ a ∈ A, ∃ b ∈ B, ∃ k : ℤ,
    z = (a + (k : ℚ) * ((p : ℚ)⁻¹ * a₀), b + (k : ℚ) * ((p : ℚ)⁻¹ * b₀))}
  zero_mem' := ⟨0, A.zero_mem, 0, B.zero_mem, 0, Prod.ext (by simp) (by simp)⟩
  add_mem' := by
    rintro _ _ ⟨a₁, ha₁, b₁, hb₁, k₁, rfl⟩ ⟨a₂, ha₂, b₂, hb₂, k₂, rfl⟩
    refine ⟨a₁ + a₂, A.add_mem ha₁ ha₂, b₁ + b₂, B.add_mem hb₁ hb₂, k₁ + k₂, Prod.ext ?_ ?_⟩ <;>
      · simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, k, rfl⟩
    refine ⟨-a, A.neg_mem ha, -b, B.neg_mem hb, -k, Prod.ext ?_ ?_⟩ <;>
      · simp only [Prod.fst_neg, Prod.snd_neg]; push_cast; ring

private lemma mem_rankOneAmalgam_iff {p : ℕ} {A B : AddSubgroup ℚ} {a₀ b₀ : ℚ} {z : ℚ × ℚ} :
    z ∈ rankOneAmalgam p A B a₀ b₀ ↔ ∃ a ∈ A, ∃ b ∈ B, ∃ k : ℤ,
      z = (a + (k : ℚ) * ((p : ℚ)⁻¹ * a₀), b + (k : ℚ) * ((p : ℚ)⁻¹ * b₀)) := by
  constructor
  · intro hz
    have hle : rankOneAmalgam p A B a₀ b₀ ≤ rankOneAmalgamSubgroup p A B a₀ b₀ := by
      rw [rankOneAmalgam_def, AddSubgroup.closure_le]
      rintro w ((⟨ha, hb⟩ | ⟨ha, hb⟩) | hw)
      · exact ⟨w.1, ha, 0, B.zero_mem, 0, Prod.ext (by simp) (by simpa using hb)⟩
      · exact ⟨0, A.zero_mem, w.2, hb, 0, Prod.ext (by simpa using ha) (by simp)⟩
      · rw [Set.mem_singleton_iff] at hw; subst hw
        exact ⟨0, A.zero_mem, 0, B.zero_mem, 1, by simp⟩
    exact hle hz
  · rintro ⟨a, ha, b, hb, k, rfl⟩
    have ha' : (a, (0 : ℚ)) ∈ rankOneAmalgam p A B a₀ b₀ :=
      AddSubgroup.subset_closure (Or.inl (Or.inl ⟨ha, rfl⟩))
    have hb' : ((0 : ℚ), b) ∈ rankOneAmalgam p A B a₀ b₀ :=
      AddSubgroup.subset_closure (Or.inl (Or.inr ⟨rfl, hb⟩))
    have hg : ((p : ℚ)⁻¹ * a₀, (p : ℚ)⁻¹ * b₀) ∈ rankOneAmalgam p A B a₀ b₀ :=
      AddSubgroup.subset_closure (Or.inr rfl)
    have hsum : (a, (0 : ℚ)) + ((0 : ℚ), b) + k • ((p : ℚ)⁻¹ * a₀, (p : ℚ)⁻¹ * b₀) =
        (a + (k : ℚ) * ((p : ℚ)⁻¹ * a₀), b + (k : ℚ) * ((p : ℚ)⁻¹ * b₀)) := by
      ext <;> simp [zsmul_eq_mul]
    exact hsum ▸ (rankOneAmalgam p A B a₀ b₀).add_mem
      ((rankOneAmalgam p A B a₀ b₀).add_mem ha' hb')
      ((rankOneAmalgam p A B a₀ b₀).zsmul_mem hg k)

private lemma exists_multiplier_of_baerType_le {p : ℕ} (hp : p.Prime)
    {A B : AddSubgroup ℚ} {a₀ : ℚ} (ha₀A : a₀ ∈ A) (ha₀p : ¬ ∃ a ∈ A, p • a = a₀)
    {b₀ : ℚ} (hb₀B : b₀ ∈ B) (hle : baerType A ⟨a₀, ha₀A⟩ ≤ baerType B ⟨b₀, hb₀B⟩) :
    ∃ M' : ℤ, (p : ℤ) ∣ 1 - M' ∧ ∀ x ∈ A, (M' : ℚ) * (x / a₀) * b₀ ∈ B := by
  classical
  have ha₀0 : a₀ ≠ 0 := fun h0 ↦ ha₀p ⟨0, A.zero_mem, by simpa using h0.symm⟩
  change CharacteristicLe (characteristicSeq A ⟨a₀, ha₀A⟩)
    (characteristicSeq B ⟨b₀, hb₀B⟩) at hle
  let Sfin : Finset Nat.Primes := hle.1.toFinset
  let N : ℕ := ∏ q ∈ Sfin, q.1 ^ (pHeight A q.1 ⟨a₀, ha₀A⟩).toNat
  have hN_pos : 0 < N := Finset.prod_pos fun q _ ↦ pow_pos q.2.pos _
  have hp_not_dvd_N : ¬ p ∣ N := by
    intro hdvd
    have hmem : ∀ S' : Finset Nat.Primes,
        p ∣ ∏ q ∈ S', q.1 ^ (pHeight A q.1 ⟨a₀, ha₀A⟩).toNat →
        ∃ q ∈ S', p ∣ q.1 ^ (pHeight A q.1 ⟨a₀, ha₀A⟩).toNat := by
      intro S'
      induction S' using Finset.induction_on with
      | empty => intro h0; simp only [Finset.prod_empty] at h0; exact absurd h0 hp.not_dvd_one
      | @insert a s ha ih =>
        intro hd
        rw [Finset.prod_insert ha] at hd
        rcases hp.dvd_mul.mp hd with h1 | h2
        · exact ⟨a, Finset.mem_insert_self a s, h1⟩
        · obtain ⟨q, hq, hqd⟩ := ih h2; exact ⟨q, Finset.mem_insert_of_mem hq, hqd⟩
    obtain ⟨q, hqS, hq_dvd⟩ := hmem Sfin hdvd
    have hpq : p = q.1 := (Nat.dvd_prime q.2).mp (hp.dvd_of_dvd_pow hq_dvd) |>.resolve_left
      hp.ne_one
    have hq_mem : ¬ (pHeight A q.1 ⟨a₀, ha₀A⟩ ≤ pHeight B q.1 ⟨b₀, hb₀B⟩) := by
      simpa [Sfin, characteristicSeq_apply] using hqS
    have hAp0 : pHeight A p ⟨a₀, ha₀A⟩ = 0 := by
      rw [← nonpos_iff_eq_zero]; refine sSup_le fun n hn ↦ ?_; by_contra hgt
      obtain ⟨g, hg⟩ := hn 1 (Order.one_le_iff_ne_zero.mpr fun h0 ↦ hgt (h0 ▸ le_rfl))
      exact ha₀p ⟨g.1, g.2, by simpa using congrArg Subtype.val hg⟩
    exact hq_mem (by rw [← hpq, hAp0]; exact bot_le)
  have hcop : IsCoprime (N : ℤ) (p : ℤ) := by
    exact_mod_cast (hp.coprime_iff_not_dvd.mpr hp_not_dvd_N).symm.isCoprime
  obtain ⟨α, β, hab⟩ := hcop
  let M' : ℤ := α * (N : ℤ)
  refine ⟨M', ⟨β, by linarith⟩, ?_⟩
  have hS_ne_top : ∀ q ∈ Sfin, pHeight A q.1 ⟨a₀, ha₀A⟩ ≠ ⊤ := fun q hqS htop ↦ by
    have hq_mem : ¬ (pHeight A q.1 ⟨a₀, ha₀A⟩ ≤ pHeight B q.1 ⟨b₀, hb₀B⟩) := by
      simpa [Sfin, characteristicSeq_apply] using hqS
    have hBtop : pHeight B q.1 ⟨b₀, hb₀B⟩ = ⊤ :=
      hle.2 q (by simpa [characteristicSeq_apply] using htop)
    exact hq_mem (hBtop ▸ le_top)
  have hdiv_step : ∀ (D : ℕ), 0 < D →
      (∀ (q : Nat.Primes) (k : ℕ), q.1 ^ k ∣ D → (k : ℕ∞) ≤ pHeight A q.1 ⟨a₀, ha₀A⟩) →
      ((M' : ℚ) / (D : ℚ)) * b₀ ∈ B := by
    intro D
    induction D using Nat.strong_induction_on with
    | ind D ih =>
      intro hDpos hD_pow
      by_cases hD1 : D = 1
      · subst hD1; simpa [zsmul_eq_mul] using B.zsmul_mem hb₀B M'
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
        have hD'mem : ((M' : ℚ) / (D' : ℚ)) * b₀ ∈ B :=
          ih D' hD'lt hD'pos fun r m hrm ↦ hD_pow r m (hrm.trans (Nat.div_dvd_of_dvd hqk_dvd))
        have hqk_mem : ((M' : ℚ) / ((q ^ k : ℕ) : ℚ)) * b₀ ∈ B := by
          let q' : Nat.Primes := ⟨q, hq⟩
          have hkA := hD_pow q' k hqk_dvd
          by_cases hqS : q' ∈ Sfin
          · have hk_le : k ≤ (pHeight A q ⟨a₀, ha₀A⟩).toNat := by
              rw [← ENat.natCast_toNat (hS_ne_top q' hqS), Nat.cast_le] at hkA; exact hkA
            have hqk_N : q ^ k ∣ N := (Nat.pow_dvd_pow q hk_le).trans
              (Finset.dvd_prod_of_mem (fun r : Nat.Primes ↦
                r.1 ^ (pHeight A r.1 ⟨a₀, ha₀A⟩).toNat) hqS)
            obtain ⟨t, ht⟩ := hqk_N
            have hM'eq : (M' : ℚ) / ((q ^ k : ℕ) : ℚ) = ((α * (t : ℤ) : ℤ) : ℚ) := by
              have hq0 : ((q ^ k : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
              rw [div_eq_iff hq0]
              have ht' : (M' : ℤ) = (α * (t : ℤ)) * ((q ^ k : ℕ) : ℤ) := by
                dsimp [M']; rw [ht]; push_cast; ring
              exact_mod_cast ht'
            rw [hM'eq]; simpa [zsmul_eq_mul] using B.zsmul_mem hb₀B (α * (t : ℤ))
          · have hq_le : pHeight A q ⟨a₀, ha₀A⟩ ≤ pHeight B q ⟨b₀, hb₀B⟩ := by
              by_contra hnot
              exact hqS (hle.1.mem_toFinset.mpr (by simpa [characteristicSeq_apply] using hnot))
            obtain ⟨y, hy⟩ := (coe_le_pHeight_iff q (⟨b₀, hb₀B⟩ : B) k).mp (hkA.trans hq_le)
            have hy_eq : b₀ / ((q ^ k : ℕ) : ℚ) = y.1 := by
              have hq0 : ((q ^ k : ℕ) : ℚ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
              rw [div_eq_iff hq0, mul_comm]
              simpa [nsmul_eq_mul] using (congrArg Subtype.val hy).symm
            rw [div_mul_eq_mul_div, mul_div_assoc, hy_eq]
            simpa [zsmul_eq_mul] using B.zsmul_mem y.2 M'
        have hsplit : ((M' : ℚ) / (D : ℚ)) * b₀ =
            u • (((M' : ℚ) / (D' : ℚ)) * b₀) + v • (((M' : ℚ) / ((q ^ k : ℕ) : ℚ)) * b₀) := by
          have hq0 : ((q ^ k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero k hq.ne_zero)
          have hD'0 : (D' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD'pos.ne'
          have huv' : (u : ℚ) * ((q ^ k : ℕ) : ℚ) + (v : ℚ) * (D' : ℚ) = 1 := by
            exact_mod_cast huv
          have hD_q : (D : ℚ) = ((q ^ k : ℕ) : ℚ) * (D' : ℚ) := by exact_mod_cast hD_eq
          simp only [zsmul_eq_mul]
          calc ((M' : ℚ) / (D : ℚ)) * b₀
              = ((u : ℚ) * ((q ^ k : ℕ) : ℚ) + (v : ℚ) * (D' : ℚ)) *
                  (((M' : ℚ) / (((q ^ k : ℕ) : ℚ) * (D' : ℚ))) * b₀) := by
                  rw [huv', one_mul, hD_q]
            _ = (u : ℚ) * (((M' : ℚ) / (D' : ℚ)) * b₀) +
                  (v : ℚ) * (((M' : ℚ) / ((q ^ k : ℕ) : ℚ)) * b₀) := by
                  field_simp [hq0, hD'0]
        rw [hsplit]
        exact B.add_mem (B.zsmul_mem hD'mem u) (B.zsmul_mem hqk_mem v)
  intro x hxA
  let r : ℚ := x / a₀
  have hmul : (M' : ℚ) * (x / a₀) * b₀ = r.num • (((M' : ℚ) / (r.den : ℚ)) * b₀) := by
    have hreq : x / a₀ = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    rw [hreq, zsmul_eq_mul]; ring
  rw [hmul]
  refine B.zsmul_mem (hdiv_step r.den r.den_pos fun q k hqk ↦ ?_) r.num
  rw [coe_le_pHeight_iff]
  have hcop_r : IsCoprime r.num (r.den : ℤ) := by
    have h' : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) := by exact_mod_cast r.reduced.isCoprime
    rcases Int.natAbs_eq r.num with hpos | hneg
    · exact hpos ▸ h'
    · exact hneg ▸ h'.neg_left
  obtain ⟨u, v, huv⟩ := hcop_r
  obtain ⟨d', hd'⟩ := hqk
  let z : A := u • ⟨x, hxA⟩ + v • ⟨a₀, ha₀A⟩
  refine ⟨d' • z, Subtype.ext ?_⟩
  have hrx : (r.den : ℚ) * x = (r.num : ℚ) * a₀ := by
    have hr := Rat.mul_den_eq_num (q := r)
    change (x / a₀) * (r.den : ℚ) = (r.num : ℚ) at hr
    rw [div_mul_eq_mul_div, div_eq_iff ha₀0] at hr
    linarith
  have hd_q : (r.den : ℚ) = (q.1 : ℚ) ^ k * (d' : ℚ) := by exact_mod_cast hd'
  have huv_q : (u : ℚ) * (r.num : ℚ) + (v : ℚ) * (r.den : ℚ) = 1 := by exact_mod_cast huv
  simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_add, AddSubgroup.coe_zsmul, nsmul_eq_mul,
    zsmul_eq_mul, Nat.cast_pow, z]
  calc (q.1 : ℚ) ^ k * ((d' : ℚ) * ((u : ℚ) * x + (v : ℚ) * a₀))
      = (u : ℚ) * ((r.den : ℚ) * x) + (v : ℚ) * ((r.den : ℚ) * a₀) := by rw [hd_q]; ring
    _ = ((u : ℚ) * (r.num : ℚ) + (v : ℚ) * (r.den : ℚ)) * a₀ := by rw [hrx]; ring
    _ = a₀ := by rw [huv_q, one_mul]

/-- Erratum witness for Example `\label{pure}` (`main.tex:442-445`): whenever $A, B \le \mathbb{Q}$
satisfy $a_0 \in A \setminus pA$, $b_0 \in B \setminus pB$, and
$\tau_A(a_0) \le \tau_B(b_0)$ (in particular when $\tau(A) < \tau(B)$), the subgroup
$\{0\} \times B$ is always a direct summand of `rankOneAmalgam p A B a₀ b₀`. -/
theorem isCompl_right_rankOneAmalgam {p : ℕ} (hp : p.Prime)
    {A B : AddSubgroup ℚ} {a₀ : ℚ} (ha₀A : a₀ ∈ A) (ha₀p : ¬ ∃ a ∈ A, p • a = a₀)
    {b₀ : ℚ} (hb₀B : b₀ ∈ B)
    (hle : baerType A ⟨a₀, ha₀A⟩ ≤ baerType B ⟨b₀, hb₀B⟩) :
    ∃ K : AddSubgroup (rankOneAmalgam p A B a₀ b₀),
      IsCompl (rankOneAmalgamRight p A B a₀ b₀) K := by
  obtain ⟨M', ⟨t, ht⟩, hmulB⟩ := exists_multiplier_of_baerType_le hp ha₀A ha₀p hb₀B hle
  have ha₀0 : a₀ ≠ 0 := fun h0 ↦ ha₀p ⟨0, A.zero_mem, by simpa using h0.symm⟩
  let c : ℚ := (M' : ℚ) * (b₀ / a₀)
  let K : AddSubgroup (rankOneAmalgam p A B a₀ b₀) :=
    { carrier := {z : rankOneAmalgam p A B a₀ b₀ | z.1.2 = c * z.1.1}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add] at ha hb ⊢
        rw [ha, hb, mul_add]
      neg_mem' := fun ha ↦ by
        simp only [Set.mem_ofPred_eq, AddSubgroup.coe_neg, Prod.fst_neg, Prod.snd_neg] at ha ⊢
        rw [ha, mul_neg] }
  refine ⟨K, isCompl_iff.mpr ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun z ⟨hzR, hzK⟩ ↦ ?_),
    codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩⟩
  · rcases hzR with ⟨b, _, hzb⟩
    have hz1 : z.1.1 = 0 := (congrArg Prod.fst hzb).symm
    have hz2 : z.1.2 = 0 := by change z.1.2 = c * z.1.1 at hzK; rw [hzK, hz1, mul_zero]
    exact Subtype.ext (Prod.ext hz1 hz2)
  · obtain ⟨a, ha, b, hb, k, hzeq⟩ := mem_rankOneAmalgam_iff.mp z.2
    have hk_mem : (z.1.1, c * z.1.1) ∈ rankOneAmalgam p A B a₀ b₀ := by
      have hx1 : z.1.1 = a + (k : ℚ) * ((p : ℚ)⁻¹ * a₀) := congrArg Prod.fst hzeq
      have hM'_z : M' = 1 - t * (p : ℤ) := by linarith
      have hM'eq : (M' : ℚ) = 1 - (t : ℚ) * (p : ℚ) := by exact_mod_cast hM'_z
      have hc_eq : c * z.1.1 =
          ((M' : ℚ) * (a / a₀) * b₀ - (k : ℚ) * (t : ℚ) * b₀) +
            (k : ℚ) * ((p : ℚ)⁻¹ * b₀) := by
        rw [hx1]
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        calc c * (a + (k : ℚ) * ((p : ℚ)⁻¹ * a₀))
            = (M' : ℚ) * (a / a₀) * b₀ + (k : ℚ) * ((M' : ℚ) * ((p : ℚ)⁻¹ * b₀)) := by
                dsimp [c]; field_simp [ha₀0]
          _ = (M' : ℚ) * (a / a₀) * b₀ +
                (k : ℚ) * ((1 - (t : ℚ) * (p : ℚ)) * ((p : ℚ)⁻¹ * b₀)) := by
                rw [hM'eq]
          _ = ((M' : ℚ) * (a / a₀) * b₀ - (k : ℚ) * (t : ℚ) * b₀) +
                (k : ℚ) * ((p : ℚ)⁻¹ * b₀) := by
                field_simp [hp0]; ring
      have hkt_mem : (k : ℚ) * (t : ℚ) * b₀ ∈ B := by
        simpa [zsmul_eq_mul, mul_assoc] using B.zsmul_mem hb₀B (k * t)
      refine mem_rankOneAmalgam_iff.mpr ⟨a, ha,
        (M' : ℚ) * (a / a₀) * b₀ - (k : ℚ) * (t : ℚ) * b₀,
        B.sub_mem (hmulB a ha) hkt_mem, k, Prod.ext hx1 hc_eq⟩
    let wK : rankOneAmalgam p A B a₀ b₀ := ⟨(z.1.1, c * z.1.1), hk_mem⟩
    let wR : rankOneAmalgam p A B a₀ b₀ := z - wK
    have hwR : wR ∈ rankOneAmalgamRight p A B a₀ b₀ := by
      have hwR_mem := mem_rankOneAmalgam_iff.mp wR.2
      obtain ⟨a', ha', b', hb', k', hw'⟩ := hwR_mem
      have hfst : a' + (k' : ℚ) * ((p : ℚ)⁻¹ * a₀) = 0 := by
        have h0 : wR.1.1 = 0 := sub_self z.1.1
        exact (congrArg Prod.fst hw').symm.trans h0
      have hpk_dvd : (p : ℤ) ∣ k' := by
        by_contra hndvd
        have hcop : IsCoprime k' (p : ℤ) := by
          have hp' : ¬ (p ∣ k'.natAbs) := fun hd ↦ hndvd (Int.natCast_dvd.mpr hd)
          have h' : IsCoprime (k'.natAbs : ℤ) (p : ℤ) := by
            exact_mod_cast (hp.coprime_iff_not_dvd.mpr hp').symm.isCoprime
          rcases Int.natAbs_eq k' with hpos | hneg
          · exact hpos ▸ h'
          · exact hneg ▸ h'.neg_left
        obtain ⟨α', β', hbez⟩ := hcop
        have hpinv : (p : ℚ)⁻¹ * a₀ ∈ A := by
          have ha_neg : (k' : ℚ) * ((p : ℚ)⁻¹ * a₀) = -a' := eq_neg_of_add_eq_zero_right hfst
          have heq : (p : ℚ)⁻¹ * a₀ = α' • (-a') + β' • a₀ := by
            have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
            have hbez_q : (α' : ℚ) * (k' : ℚ) + (β' : ℚ) * (p : ℚ) = 1 := by exact_mod_cast hbez
            simp only [zsmul_eq_mul, ← ha_neg]
            calc (p : ℚ)⁻¹ * a₀
                = ((α' : ℚ) * (k' : ℚ) + (β' : ℚ) * (p : ℚ)) * ((p : ℚ)⁻¹ * a₀) := by
                  rw [hbez_q, one_mul]
              _ = (α' : ℚ) * ((k' : ℚ) * ((p : ℚ)⁻¹ * a₀)) + (β' : ℚ) * a₀ := by
                  field_simp [hp0]
          exact heq ▸ A.add_mem (A.zsmul_mem (A.neg_mem ha') α') (A.zsmul_mem ha₀A β')
        exact ha₀p ⟨(p : ℚ)⁻¹ * a₀, hpinv, by
          have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
          simp [nsmul_eq_mul, mul_inv_cancel_left₀ hp0]⟩
      obtain ⟨k'', rfl⟩ := hpk_dvd
      have hsnd : wR.1.2 ∈ B := by
        rw [congrArg Prod.snd hw']
        have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
        have heq : b' + ((p : ℤ) * k'' : ℤ) * ((p : ℚ)⁻¹ * b₀) = b' + (k'' : ℚ) * b₀ := by
          push_cast; field_simp [hp0]
        rw [heq]
        exact B.add_mem hb' (by simpa [zsmul_eq_mul] using B.zsmul_mem hb₀B k'')
      exact ⟨wR.1.2, hsnd, Prod.ext (sub_self z.1.1).symm rfl⟩
    have hwK : wK ∈ K := rfl
    exact AddSubgroup.mem_sup.mpr ⟨wR, hwR, wK, hwK, sub_add_cancel z wK⟩

/-- Concrete non-vacuity witness for `isCompl_right_rankOneAmalgam`: with $p = 2$,
$A = \mathbb{Z}$, and $B = \mathrm{ratTypeSubgroup}\,(q \mapsto \mathbf{1}_{q \ne 2} \cdot \infty)$,
all hypotheses of Example `\label{pure}` hold (including $\tau(A) < \tau(B)$), yet $\{0\} \times B$
is still a direct summand of `rankOneAmalgam 2 A B 1 1`. -/
theorem isCompl_right_rankOneAmalgam_concrete :
    let A : AddSubgroup ℚ := AddSubgroup.zmultiples 1
    let χ₂ : CharacteristicSeq := fun q ↦ if q.1 = 2 then 0 else ⊤
    let B : AddSubgroup ℚ := ratTypeSubgroup χ₂
    ∃ (hA1 : (1 : ℚ) ∈ A) (hB1 : (1 : ℚ) ∈ B),
      baerType A ⟨1, hA1⟩ < baerType B ⟨1, hB1⟩ ∧
      ∃ K : AddSubgroup (rankOneAmalgam 2 A B 1 1),
        IsCompl (rankOneAmalgamRight 2 A B 1 1) K := by
  intro A χ₂ B
  have hA1 : (1 : ℚ) ∈ A := AddSubgroup.mem_zmultiples 1
  have hB1 : (1 : ℚ) ∈ B := one_mem_ratTypeSubgroup χ₂
  have hAp : ¬ ∃ a ∈ A, (2 : ℕ) • a = (1 : ℚ) := by
    rintro ⟨a, ha, ha2⟩
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp ha
    have hmul : (2 : ℤ) * m = 1 := by
      exact_mod_cast (by simpa [zsmul_eq_mul, nsmul_eq_mul] using ha2 :
        ((2 : ℤ) * m : ℚ) = 1)
    omega
  have hbaerA : baerType A ⟨1, hA1⟩ = Quotient.mk characteristicSetoid (fun _ ↦ 0) := by
    apply Quotient.sound
    have hz : ∀ q : Nat.Primes, pHeight A q.1 ⟨1, hA1⟩ = 0 := fun q ↦ by
      rw [← nonpos_iff_eq_zero]; refine sSup_le fun n hn ↦ ?_; by_contra hgt
      obtain ⟨g, hg⟩ := hn 1 (Order.one_le_iff_ne_zero.mpr fun h0 ↦ hgt (h0 ▸ le_rfl))
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp g.2
      have hmul : (q.1 : ℤ) * m = 1 := by
        have hv := congrArg Subtype.val hg
        simp only [AddSubgroup.coe_nsmul, nsmul_eq_mul, pow_one, ← hm, zsmul_eq_mul,
          mul_one] at hv
        exact_mod_cast hv
      exact q.2.ne_one (Int.ofNat.inj
        (Int.eq_one_of_mul_eq_one_right (Int.natCast_nonneg q.1) hmul))
    refine ⟨?_, ?_⟩ <;> simp [characteristicSeq_apply, hz]
  have hbaerB : baerType B ⟨1, hB1⟩ = Quotient.mk characteristicSetoid χ₂ := by
    have h10 : (⟨1, hB1⟩ : B) ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
    exact baerType_ratTypeSubgroup_eq χ₂ h10
  have hle : baerType A ⟨1, hA1⟩ ≤ baerType B ⟨1, hB1⟩ := by
    rw [hbaerA, hbaerB]
    change CharacteristicLe (fun _ ↦ 0) χ₂
    refine ⟨by simp, fun q hq ↦ absurd hq (by simp)⟩
  have hlt : baerType A ⟨1, hA1⟩ < baerType B ⟨1, hB1⟩ := by
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rw [hbaerA, hbaerB] at heq
    have hrel := Quotient.exact heq
    have h3 := (hrel.2 ⟨3, Nat.prime_three⟩).mpr (by simp [χ₂])
    simp at h3
  exact ⟨hA1, hB1, hlt, isCompl_right_rankOneAmalgam Nat.prime_two hA1 hAp hB1 hle⟩

end RankOneAmalgamErratum

section ExamplePure

open scoped Cardinal DirectSum

/-- The local ring $\mathbb{Z}_{(2)} = \{y \in \mathbb{Q} \mid \|y\|_2 \le 1\}$ as an additive
subgroup of $\mathbb{Q}$. -/
@[expose] noncomputable def ratLocalTwoInt : AddSubgroup ℚ :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  { carrier := {y : ℚ | ‖(y : ℚ_[2])‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb ↦ by
      change ‖((a + b : ℚ) : ℚ_[2])‖ ≤ 1
      rw [Rat.cast_add]
      exact (Padic.nonarchimedean _ _).trans (max_le ha hb)
    neg_mem' := fun {a} ha ↦ by
      change ‖((-a : ℚ) : ℚ_[2])‖ ≤ 1
      rw [Rat.cast_neg, norm_neg]
      exact ha }

/-- Membership characterization for `ratLocalTwoInt`. -/
@[simp]
theorem mem_ratLocalTwoInt_iff (y : ℚ) :
    y ∈ ratLocalTwoInt ↔ let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; ‖(y : ℚ_[2])‖ ≤ 1 :=
  Iff.rfl

private lemma padic_norm_odd_nat_eq_one {m : ℕ} (hm : ¬ 2 ∣ m) :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    ‖(m : ℚ_[2])‖ = 1 :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  Padic.norm_natCast_eq_one_iff.mpr (Nat.prime_two.coprime_iff_not_dvd.mpr hm)

private lemma ratLocalTwoInt_isSISimple : IsSISimple ratLocalTwoInt := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnt : Nontrivial ratLocalTwoInt :=
    ⟨⟨⟨1, by simp [ratLocalTwoInt]⟩, 0, by simp [Subtype.ext_iff]⟩⟩
  exact isSISimple_of_addSubgroup_rat hnt

/-- The torsion-free pullback group associated with $\varphi : \mathbb{Z}^{\mathbb{N}} \to
\mathbb{Q}/\mathbb{Z}_{(2)}$:
$G_\varphi = \{(x, q) \in \mathbb{Z}^{\mathbb{N}} \times \mathbb{Q} \mid q \bmod \mathbb{Z}_{(2)}
= \varphi(x)\}$. -/
@[expose] noncomputable def padicPullbackGroup (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    AddSubgroup ((ℕ → ℤ) × ℚ) :=
  { carrier := {z : (ℕ → ℤ) × ℚ | QuotientAddGroup.mk z.2 = φ z.1}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb ↦ by
      change QuotientAddGroup.mk (a.2 + b.2) = φ (a.1 + b.1)
      rw [QuotientAddGroup.mk_add, map_add, ha, hb]
    neg_mem' := fun {a} ha ↦ by
      change QuotientAddGroup.mk (-a.2) = φ (-a.1)
      rw [QuotientAddGroup.mk_neg, map_neg, ha] }

/-- Membership characterization for `padicPullbackGroup`. -/
@[simp]
theorem mem_padicPullbackGroup_iff (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) (z : (ℕ → ℤ) × ℚ) :
    z ∈ padicPullbackGroup φ ↔ QuotientAddGroup.mk z.2 = φ z.1 :=
  Iff.rfl

/-- The kernel subgroup $\{0\} \times \mathbb{Z}_{(2)} \le G_\varphi$. -/
@[expose] noncomputable def padicPullbackLeftKer (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    AddSubgroup (padicPullbackGroup φ) where
  carrier := {z : padicPullbackGroup φ | z.1.1 = 0}
  zero_mem' := rfl
  add_mem' ha hb := by
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_add, Prod.fst_add] at ha hb ⊢
    rw [ha, hb, add_zero]
  neg_mem' ha := by
    simp only [Set.mem_ofPred_eq, AddSubgroup.coe_neg, Prod.fst_neg] at ha ⊢
    rw [ha, neg_zero]

/-- Membership characterization for `padicPullbackLeftKer`. -/
@[simp]
theorem mem_padicPullbackLeftKer_iff (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt))
    (z : padicPullbackGroup φ) :
    z ∈ padicPullbackLeftKer φ ↔ z.1.1 = 0 :=
  Iff.rfl

private noncomputable def padicPullbackLeftKer_addEquiv (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    padicPullbackLeftKer φ ≃+ ratLocalTwoInt where
  toFun z := ⟨z.1.1.2, by
    have hz : QuotientAddGroup.mk z.1.1.2 = φ z.1.1.1 := z.1.2
    have h0 : z.1.1.1 = 0 := z.2
    rw [h0, map_zero] at hz
    exact (QuotientAddGroup.eq_zero_iff _).mp hz⟩
  invFun y := ⟨⟨(0, y.1), by
    change QuotientAddGroup.mk y.1 = φ 0
    rw [map_zero, (QuotientAddGroup.eq_zero_iff _).mpr y.2]⟩, rfl⟩
  left_inv z := Subtype.ext <| Subtype.ext <| Prod.ext z.2.symm rfl
  right_inv _ := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl

private lemma padicPullbackLeftKer_isPureSubgroup (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    IsPureSubgroup (padicPullbackLeftKer φ) := fun n hn g hng ↦ by
  refine ⟨g, ?_, rfl⟩
  rw [mem_padicPullbackLeftKer_iff] at hng ⊢
  ext k
  have hk : (n : ℤ) * g.1.1 k = 0 := by
    simpa [zsmul_eq_mul] using congrFun hng k
  exact (mul_eq_zero.mp hk).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

private lemma padicPullbackLeftKer_isStronglyInvariant (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    IsStronglyInvariant (padicPullbackLeftKer φ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [isStronglyInvariant_iff]
  intro ψ z
  rw [mem_padicPullbackLeftKer_iff]
  ext m
  have h3dvd : ∀ k : ℕ, (3 ^ k : ℤ) ∣ (ψ z).1.1 m := fun k ↦ by
    have hz0 : z.1.1.1 = 0 := z.2
    have hz_mem : ‖(z.1.1.2 : ℚ_[2])‖ ≤ 1 := by
      have hz := z.1.2
      rw [mem_padicPullbackGroup_iff, hz0, map_zero] at hz
      exact (QuotientAddGroup.eq_zero_iff _).mp hz
    have h3norm : ‖((3 ^ k : ℕ) : ℚ_[2])‖ = 1 :=
      padic_norm_odd_nat_eq_one fun h ↦ absurd (Nat.prime_two.dvd_of_dvd_pow h) (by decide)
    have hw_mem : ‖((z.1.1.2 / ((3 ^ k : ℕ) : ℚ) : ℚ) : ℚ_[2])‖ ≤ 1 := by
      rw [Rat.cast_div, Rat.cast_natCast, norm_div, h3norm, div_one]
      exact hz_mem
    let w : padicPullbackLeftKer φ :=
      ⟨⟨(0, z.1.1.2 / ((3 ^ k : ℕ) : ℚ)), by
        rw [mem_padicPullbackGroup_iff, map_zero]
        exact (QuotientAddGroup.eq_zero_iff _).mpr hw_mem⟩, rfl⟩
    have hw_eq : (3 ^ k : ℕ) • w = z := by
      refine Subtype.ext <| Subtype.ext <| Prod.ext ?_ ?_
      · change (3 ^ k : ℕ) • (0 : ℕ → ℤ) = z.1.1.1
        rw [smul_zero, hz0]
      · change (3 ^ k : ℕ) • (z.1.1.2 / ((3 ^ k : ℕ) : ℚ)) = z.1.1.2
        rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]
    have hψw := congrFun (congrArg (fun u : padicPullbackGroup φ ↦ u.1.1) (map_nsmul ψ (3 ^ k) w)) m
    rw [hw_eq] at hψw
    refine ⟨(ψ w).1.1 m, ?_⟩
    simpa [nsmul_eq_mul] using hψw
  by_contra hne
  let a : ℤ := (ψ z).1.1 m
  have hlt : a.natAbs < 3 ^ (a.natAbs + 1) := by
    have h1 : a.natAbs < 2 ^ a.natAbs := Nat.lt_two_pow_self
    have h2 : 2 ^ a.natAbs < 3 ^ (a.natAbs + 1) :=
      (Nat.pow_le_pow_left (by decide : 2 ≤ 3) a.natAbs).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 3) (Nat.lt_succ_self _))
    exact h1.trans h2
  have hd : 3 ^ (a.natAbs + 1) ∣ a.natAbs := Int.natCast_dvd.mp (by
    exact_mod_cast h3dvd (a.natAbs + 1))
  exact absurd (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd) (not_le_of_gt hlt)

private lemma padicPullbackGroup_nontrivial (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    Nontrivial (padicPullbackGroup φ) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨⟨⟨(0, 1), ?_⟩, 0, by simp [Subtype.ext_iff]⟩⟩
  rw [mem_padicPullbackGroup_iff, map_zero, QuotientAddGroup.eq_zero_iff]
  simp [ratLocalTwoInt]

private lemma padicPullbackLeftKer_ne_bot (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    padicPullbackLeftKer φ ≠ ⊥ := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hbot
  have h1 : (⟨(0, 1), by
    rw [mem_padicPullbackGroup_iff, map_zero, QuotientAddGroup.eq_zero_iff]
    simp [ratLocalTwoInt]⟩ : padicPullbackGroup φ) ∈ padicPullbackLeftKer φ := rfl
  rw [hbot, AddSubgroup.mem_bot] at h1
  have h2 := congrArg (fun u : padicPullbackGroup φ ↦ u.1.2) h1
  simp at h2

private lemma padicPullbackLeftKer_ne_top (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    padicPullbackLeftKer φ ≠ ⊤ := by
  intro htop
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (φ (fun _ ↦ 1))
  have hg : ((fun _ : ℕ ↦ (1 : ℤ)), q) ∈ padicPullbackGroup φ := hq
  have hmem : (⟨((fun _ : ℕ ↦ (1 : ℤ)), q), hg⟩ : padicPullbackGroup φ) ∈
      padicPullbackLeftKer φ := htop ▸ trivial
  have h0 := congrFun hmem 0
  simp at h0

private lemma isISI_padicPullbackGroup (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt)) :
    IsISI (padicPullbackGroup φ) := by
  have : Nontrivial (padicPullbackGroup φ) := padicPullbackGroup_nontrivial φ
  have huniq : ∀ H : AddSubgroup (padicPullbackGroup φ),
      IsStronglyInvariant H → H ≠ ⊥ → H ≠ ⊤ → H = padicPullbackLeftKer φ := by
    intro H hH hHb hHt
    by_cases hle : H ≤ padicPullbackLeftKer φ
    · let B₀ := padicPullbackLeftKer φ
      let H' : AddSubgroup B₀ := H.comap B₀.subtype
      have hH'b : H' ≠ ⊥ := by
        intro hbot; apply hHb; refine eq_bot_iff.mpr fun z hz ↦ ?_
        have hz' : (⟨z, hle hz⟩ : B₀) ∈ H' := hz
        rw [hbot, AddSubgroup.mem_bot] at hz'
        exact congrArg Subtype.val hz'
      have hH'si : IsStronglyInvariant H' := by
        rw [isStronglyInvariant_iff]
        intro ψ x
        let e : H →+ H' :=
          { toFun := fun z ↦ ⟨⟨z.1, hle z.2⟩, z.2⟩
            map_zero' := rfl
            map_add' := fun _ _ ↦ rfl }
        have hmem : (B₀.subtype (ψ (e ⟨x.1.1, x.2⟩)) : padicPullbackGroup φ) ∈ H :=
          (isStronglyInvariant_iff H).mp hH (B₀.subtype.comp (ψ.comp e)) ⟨x.1.1, x.2⟩
        exact hmem
      have hBsi : IsSISimple B₀ :=
        ratLocalTwoInt_isSISimple.congr (padicPullbackLeftKer_addEquiv φ).symm
      have hH't : H' = ⊤ := (hBsi.2 H' hH'si).resolve_left hH'b
      refine le_antisymm hle fun z hzB ↦ ?_
      have hz' : (⟨z, hzB⟩ : B₀) ∈ H' := hH't ▸ trivial
      exact hz'
    · exfalso
      obtain ⟨h₀, hh₀H, hh₀B⟩ := IsConcreteLE.not_le_iff_exists.mp hle
      have hh₀_ne : h₀.1.1 ≠ 0 := by simpa [mem_padicPullbackLeftKer_iff] using hh₀B
      obtain ⟨k, hk0⟩ : ∃ k : ℕ, h₀.1.1 k ≠ 0 := by
        by_contra hno; push Not at hno; exact hh₀_ne (funext hno)
      let proj : H →+ ℤ :=
        { toFun := fun h ↦ h.1.1.1 k
          map_zero' := rfl
          map_add' := fun _ _ ↦ rfl }
      have hproj_ne : proj.range ≠ ⊥ := by
        intro hbot
        have hmem : h₀.1.1 k ∈ proj.range := ⟨⟨h₀, hh₀H⟩, rfl⟩
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact hk0 hmem
      have hcyc : IsAddCyclic proj.range := inferInstance
      obtain ⟨⟨m, hm_mem⟩, hm⟩ := hcyc.exists_generator
      have hm_ne : m ≠ 0 := by
        intro hm0; apply hproj_ne; rw [eq_bot_iff]; rintro x hx
        obtain ⟨k', hk'⟩ := hm ⟨x, hx⟩
        have hv := congrArg Subtype.val hk'
        simpa [hm0] using hv.symm
      have hsub : ∀ x ∈ proj.range, x ∈ AddSubgroup.zmultiples m := fun x hx ↦ by
        obtain ⟨k', hk'⟩ := hm ⟨x, hx⟩
        exact ⟨k', congrArg Subtype.val hk'⟩
      let f₀ : H →+ AddSubgroup.zmultiples m :=
        { toFun := fun h ↦ ⟨proj h, hsub (proj h) ⟨h, rfl⟩⟩
          map_zero' := by ext; simp
          map_add' := fun a b ↦ by ext; simp }
      let e : H →+ ℤ := (AddSubgroup.zmultiplesEquivInt hm_ne).toAddMonoidHom.comp f₀
      obtain ⟨h₁, hh₁_eq⟩ : ∃ h₁ : H, proj h₁ = m := AddMonoidHom.mem_range.mp hm_mem
      have he_map : e h₁ = 1 := by
        change AddSubgroup.zmultiplesEquivInt hm_ne ⟨proj h₁, _⟩ = 1
        have hsub' : (⟨proj h₁, hsub (proj h₁) ⟨h₁, rfl⟩⟩ : AddSubgroup.zmultiples m) =
            ⟨(1 : ℤ) • m, AddSubgroup.zsmul_mem_zmultiples m 1⟩ := by
          ext; simpa [one_zsmul] using hh₁_eq
        rw [hsub']
        exact AddSubgroup.zmultiplesEquivInt_apply_zsmul hm_ne 1
      apply hHt
      refine eq_top_iff.mpr fun g _ ↦ ?_
      let ψ : H →+ padicPullbackGroup φ :=
        { toFun := fun h ↦ (e h) • g
          map_zero' := by simp
          map_add' := fun a b ↦ by simp [add_zsmul] }
      have hmem : ψ h₁ ∈ H := (isStronglyInvariant_iff H).mp hH ψ h₁
      have hval : ψ h₁ = g := by simp [ψ, he_map]
      exact hval ▸ hmem
  refine ⟨‹_›, fun S₁ S₂ h1 h1b h1t h2 h2b h2t ↦ ?_⟩
  rw [huniq S₁ h1 h1b h1t, huniq S₂ h2 h2b h2t]
  exact ⟨AddEquiv.refl _⟩

private lemma padicPullbackLeftKer_not_isCompl
    (φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt))
    (hunlift : ¬ ∃ s : (ℕ → ℤ) →+ ℚ, ∀ x : ℕ → ℤ, QuotientAddGroup.mk (s x) = φ x) :
    ¬ ∃ K : AddSubgroup (padicPullbackGroup φ), IsCompl (padicPullbackLeftKer φ) K := by
  rintro ⟨K, hK⟩
  have hsurj : Function.Surjective (fun k : K ↦ k.1.1.1) := fun x ↦ by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective (φ x)
    let g : padicPullbackGroup φ := ⟨(x, q), hq⟩
    obtain ⟨b, hb, k, hk, hbk⟩ :=
      AddSubgroup.mem_sup.mp (hK.codisjoint.eq_top ▸ trivial : g ∈ padicPullbackLeftKer φ ⊔ K)
    refine ⟨⟨k, hk⟩, ?_⟩
    have h1 : b.1.1 + k.1.1 = g.1.1 := congrArg (fun u : padicPullbackGroup φ ↦ u.1.1) hbk
    rw [hb] at h1
    simpa [g] using h1
  have hinj : Function.Injective (fun k : K ↦ k.1.1.1) := fun k₁ k₂ h12 ↦ by
    apply Subtype.ext
    rw [← sub_eq_zero]
    have hmemB : k₁.1 - k₂.1 ∈ padicPullbackLeftKer φ := by
      rw [mem_padicPullbackLeftKer_iff]
      exact sub_eq_zero.mpr h12
    have hmemK : k₁.1 - k₂.1 ∈ K := K.sub_mem k₁.2 k₂.2
    exact AddSubgroup.mem_bot.mp (hK.disjoint.le_bot ⟨hmemB, hmemK⟩)
  let e : K ≃+ (ℕ → ℤ) :=
    AddEquiv.ofBijective
      ({ toFun := fun k ↦ k.1.1.1
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } : K →+ (ℕ → ℤ))
      ⟨hinj, hsurj⟩
  let s : (ℕ → ℤ) →+ ℚ :=
    { toFun := fun x ↦ (e.symm x).1.1.2
      map_zero' := by simp
      map_add' := fun a b ↦ by simp }
  refine hunlift ⟨s, fun x ↦ ?_⟩
  have heq : (e.symm x).1.1.1 = x := e.apply_symm_apply x
  have hmem := (e.symm x).1.2
  rw [mem_padicPullbackGroup_iff, heq] at hmem
  exact hmem

private noncomputable def padicTwoIntAddSubgroup : AddSubgroup ℚ_[2] :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  { carrier := {z : ℚ_[2] | ‖z‖ ≤ 1}
    zero_mem' := by simp
    add_mem' := fun ha hb ↦ (Padic.nonarchimedean _ _).trans (max_le ha hb)
    neg_mem' := fun ha ↦ by simpa [norm_neg] using ha }

private noncomputable def ratLocalQuotEquivPadicQuot :
    (ℚ ⧸ ratLocalTwoInt) ≃+
      (let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩; ℚ_[2] ⧸ padicTwoIntAddSubgroup) :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f : (ℚ ⧸ ratLocalTwoInt) →+ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) :=
    QuotientAddGroup.map ratLocalTwoInt padicTwoIntAddSubgroup
      (Rat.castHom ℚ_[2]).toAddMonoidHom fun _ h ↦ h
  have hinj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    change QuotientAddGroup.mk (q : ℚ_[2]) = 0 at hx
    rw [QuotientAddGroup.eq_zero_iff] at hx
    exact (QuotientAddGroup.eq_zero_iff q).mpr hx
  have hsurj : Function.Surjective f := fun y ↦ by
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖z‖ (by norm_num : (1 : ℝ) < 2)
    have h2knorm : ‖((2 : ℕ) : ℚ_[2]) ^ k * z‖ ≤ 1 := by
      rw [norm_mul, norm_pow, Padic.norm_p, Nat.cast_ofNat, inv_pow]
      calc ((2 : ℝ) ^ k)⁻¹ * ‖z‖ ≤ ((2 : ℝ) ^ k)⁻¹ * (2 : ℝ) ^ k :=
            mul_le_mul_of_nonneg_left hk.le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by positivity)
    let u : ℤ_[2] := ⟨((2 : ℕ) : ℚ_[2]) ^ k * z, h2knorm⟩
    let a : ℕ := (u.toZModPow k).val
    have hau : ‖(u : ℚ_[2]) - (a : ℚ_[2])‖ ≤ (2 : ℝ) ^ (-k : ℤ) := by
      have hker : u - (a : ℤ_[2]) ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ k} := by
        rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
          ZMod.natCast_zmod_val, sub_self]
      have hle := (PadicInt.norm_le_pow_iff_mem_span_pow _ k).mpr hker
      rwa [← PadicInt.norm_coe, PadicInt.coe_sub, PadicInt.coe_natCast] at hle
    let q : ℚ := (a : ℚ) / (2 : ℚ) ^ k
    refine ⟨QuotientAddGroup.mk q, ?_⟩
    change QuotientAddGroup.mk (q : ℚ_[2]) = QuotientAddGroup.mk z
    rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub, sub_eq_neg_add, add_comm]
    change ‖(q : ℚ_[2]) + -z‖ ≤ 1
    rw [← sub_eq_add_neg]
    have h2p0 : ((2 : ℕ) : ℚ_[2]) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have heq : (q : ℚ_[2]) - z = ((a : ℚ_[2]) - (u : ℚ_[2])) / ((2 : ℕ) : ℚ_[2]) ^ k := by
      dsimp [q, u]; push_cast; field_simp [h2p0]
    rw [heq, norm_div, norm_pow, Padic.norm_p, Nat.cast_ofNat, inv_pow, ← zpow_natCast,
      ← zpow_neg, div_le_one (zpow_pos (by norm_num) _)]
    simpa [norm_sub_rev] using hau
  AddEquiv.ofBijective f ⟨hinj, hsurj⟩

private lemma module_baer_padicQuot (_ : Fact (Nat.Prime 2)) :
    Module.Baer ℤ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) := by
  intro I g
  let d : ℤ := Submodule.IsPrincipal.generator I
  have hd_mem : d ∈ I := Submodule.IsPrincipal.generator_mem I
  have hIeq : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
  by_cases hd0 : d = 0
  · refine ⟨0, fun x hx ↦ ?_⟩
    rw [hIeq, Ideal.mem_span_singleton] at hx
    obtain ⟨m, rfl⟩ := hx
    simp only [d, hd0, zero_mul, LinearMap.zero_apply]
    change (0 : ℚ_[2] ⧸ padicTwoIntAddSubgroup) = g 0
    rw [map_zero]
  · obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (g ⟨d, hd_mem⟩)
    have hdq : (d : ℚ_[2]) ≠ 0 := Int.cast_ne_zero.mpr hd0
    let y : ℚ_[2] ⧸ padicTwoIntAddSubgroup := QuotientAddGroup.mk ((d : ℚ_[2])⁻¹ * z)
    have hdy : d • y = g ⟨d, hd_mem⟩ := by
      rw [← hz]
      change QuotientAddGroup.mk (d • ((d : ℚ_[2])⁻¹ * z)) = QuotientAddGroup.mk z
      rw [zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hdq, one_mul]
    refine ⟨LinearMap.toSpanSingleton ℤ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) y, fun x hx ↦ ?_⟩
    have hx' : x ∈ Ideal.span {d} := hIeq ▸ hx
    obtain ⟨m, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    have hmul : (⟨d * m, hx⟩ : I) = m • ⟨d, hd_mem⟩ := by
      ext; simp [mul_comm]
    rw [hmul, map_zsmul, LinearMap.toSpanSingleton_apply, ← hdy, mul_comm d m, mul_zsmul]

private def encodePrefix : (ℕ → Bool) → ℕ → ℕ
  | _, 0 => 0
  | α, k + 1 => 2 * encodePrefix α k + if α k then 1 else 0

private lemma encodePrefix_inj_lt {α β : ℕ → Bool} {k : ℕ}
    (h : encodePrefix α k = encodePrefix β k) : ∀ j < k, α j = β j := by
  induction k with
  | zero => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | succ k ih =>
    intro j hj
    simp only [encodePrefix] at h
    have hlast : α k = β k := by
      cases h1 : α k <;> cases h2 : β k <;> simp_all <;> omega
    have hpre : encodePrefix α k = encodePrefix β k := by
      rw [hlast] at h; omega
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih hpre j hlt
    · exact hlast

private def idx (α : ℕ → Bool) (k : ℕ) : ℕ :=
  (2 * encodePrefix α k + 1) * 2 ^ k

private lemma lt_idx (α : ℕ → Bool) (k : ℕ) : k < idx α k := by
  have h1 : k < 2 ^ k := Nat.lt_two_pow_self
  have h2 : 2 ^ k ≤ idx α k := by simp [idx]
  exact h1.trans_le h2

private lemma idx_eq_iff {α β : ℕ → Bool} {k m : ℕ} (h : idx α k = idx β m) :
    k = m ∧ encodePrefix α k = encodePrefix β k := by
  have hmain : ∀ {a b x y : ℕ}, x ≤ y →
      (2 * a + 1) * 2 ^ x = (2 * b + 1) * 2 ^ y → x = y ∧ a = b := by
    intro a b x y hxy heq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    rw [pow_add, mul_comm (2 ^ x), ← mul_assoc] at heq
    have heq' : 2 * a + 1 = (2 * b + 1) * 2 ^ d :=
      Nat.mul_right_cancel (pow_pos (by decide : 0 < 2) x) heq
    have hd0 : d = 0 := by
      by_contra hd
      have h2dvd : 2 ∣ (2 * b + 1) * 2 ^ d :=
        dvd_mul_of_dvd_right (dvd_pow_self 2 hd) _
      rw [← heq'] at h2dvd
      omega
    subst hd0
    simp only [pow_zero, mul_one] at heq'
    exact ⟨rfl, by omega⟩
  rcases le_total k m with hkm | hmk
  · obtain ⟨rfl, hp⟩ := hmain hkm h
    exact ⟨rfl, hp⟩
  · obtain ⟨rfl, hp⟩ := hmain hmk h.symm
    exact ⟨rfl, hp.symm⟩

private def finSuppSeqSubgroup : AddSubgroup (ℕ → ℤ) where
  carrier := {x : ℕ → ℤ | ∃ N : ℕ, ∀ n ≥ N, x n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' := fun ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ ↦ ⟨max N₁ N₂, fun n hn ↦ by
    rw [Pi.add_apply, h₁ n (le_trans (le_max_left _ _) hn),
      h₂ n (le_trans (le_max_right _ _) hn), add_zero]⟩
  neg_mem' := fun ⟨N, h⟩ ↦ ⟨N, fun n hn ↦ by rw [Pi.neg_apply, h n hn, neg_zero]⟩

private def divGen (α : ℕ → Bool) (q : ℚ) : ℕ → ℤ := fun n ↦
  if (∃ k ≤ n, n = idx α k) ∧ q.den ≤ n then
    q.num * ((Nat.factorial n / q.den : ℕ) : ℤ)
  else 0

private lemma divGen_add (α : ℕ → Bool) (q₁ q₂ : ℚ) :
    divGen α (q₁ + q₂) - (divGen α q₁ + divGen α q₂) ∈ finSuppSeqSubgroup := by
  refine ⟨max q₁.den (max q₂.den (q₁ + q₂).den), fun n hn ↦ ?_⟩
  have h1 : q₁.den ≤ n := le_trans (le_max_left _ _) hn
  have h2 : q₂.den ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have h3 : (q₁ + q₂).den ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  simp only [Pi.sub_apply, Pi.add_apply, divGen]
  by_cases hid : ∃ k ≤ n, n = idx α k
  · simp only [hid, h1, h2, h3, and_self, ↓reduceIte]
    have hd1 : q₁.den ∣ Nat.factorial n := Nat.dvd_factorial q₁.den_pos h1
    have hd2 : q₂.den ∣ Nat.factorial n := Nat.dvd_factorial q₂.den_pos h2
    have hd3 : (q₁ + q₂).den ∣ Nat.factorial n := Nat.dvd_factorial (q₁ + q₂).den_pos h3
    have hterm : ∀ q : ℚ,
        (q.num : ℚ) * ((Nat.factorial n : ℚ) / (q.den : ℚ)) = q * (Nat.factorial n : ℚ) :=
      fun q ↦ by
        calc (q.num : ℚ) * ((Nat.factorial n : ℚ) / (q.den : ℚ))
            = ((q.num : ℚ) / (q.den : ℚ)) * (Nat.factorial n : ℚ) := by ring
          _ = q * (Nat.factorial n : ℚ) := by rw [Rat.num_div_den]
    have hqeq : (((q₁ + q₂).num * ((Nat.factorial n / (q₁ + q₂).den : ℕ) : ℤ) : ℤ) : ℚ) =
        ((q₁.num * ((Nat.factorial n / q₁.den : ℕ) : ℤ) +
          q₂.num * ((Nat.factorial n / q₂.den : ℕ) : ℤ) : ℤ) : ℚ) := by
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      rw [Nat.cast_div hd1 (Nat.cast_ne_zero.mpr q₁.den_nz),
        Nat.cast_div hd2 (Nat.cast_ne_zero.mpr q₂.den_nz),
        Nat.cast_div hd3 (Nat.cast_ne_zero.mpr (q₁ + q₂).den_nz),
        hterm q₁, hterm q₂, hterm (q₁ + q₂), add_mul]
    have hint : (q₁ + q₂).num * ((Nat.factorial n / (q₁ + q₂).den : ℕ) : ℤ) =
        q₁.num * ((Nat.factorial n / q₁.den : ℕ) : ℤ) +
          q₂.num * ((Nat.factorial n / q₂.den : ℕ) : ℤ) := by
      exact_mod_cast hqeq
    omega
  · simp [hid]

private noncomputable def evalSum :
    ((ℕ → Bool) →₀ ℚ) →+ ((ℕ → ℤ) ⧸ finSuppSeqSubgroup) :=
  Finsupp.liftAddHom fun α ↦
    { toFun := fun q ↦ QuotientAddGroup.mk (divGen α q)
      map_zero' := by
        change QuotientAddGroup.mk (divGen α 0) = 0
        rw [QuotientAddGroup.eq_zero_iff]
        exact ⟨0, fun n _ ↦ by simp [divGen]⟩
      map_add' := fun q₁ q₂ ↦ by
        change QuotientAddGroup.mk (divGen α (q₁ + q₂)) =
          QuotientAddGroup.mk (divGen α q₁) + QuotientAddGroup.mk (divGen α q₂)
        rw [← QuotientAddGroup.mk_add, eq_comm, QuotientAddGroup.eq, neg_add_eq_sub,
          sub_eq_neg_add, add_comm, ← sub_eq_add_neg]
        exact divGen_add α q₁ q₂ }

private lemma evalSum_injective : Function.Injective evalSum := by
  classical
  refine (injective_iff_map_eq_zero evalSum).mpr fun f hf ↦ ?_
  by_contra hf0
  have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf0
  obtain ⟨α₀, hα₀⟩ := hsupp
  have hdiff : ∀ β ∈ f.support, β ≠ α₀ → ∃ j : ℕ, α₀ j ≠ β j := fun β _ hne ↦ by
    by_contra hno; push Not at hno; exact hne (funext hno).symm
  choose jdiff hjdiff using fun β (hβ : β ∈ f.support.erase α₀) ↦
    hdiff β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)
  have hrep : evalSum f = QuotientAddGroup.mk (∑ β ∈ f.support, divGen β (f β)) := by
    change (Finsupp.liftAddHom _ f : (ℕ → ℤ) ⧸ finSuppSeqSubgroup) = _
    rw [Finsupp.liftAddHom_apply]
    change (∑ x ∈ f.support, QuotientAddGroup.mk (divGen x (f x))) =
      QuotientAddGroup.mk' finSuppSeqSubgroup (∑ β ∈ f.support, divGen β (f β))
    rw [map_sum]
    rfl
  rw [hrep, QuotientAddGroup.eq_zero_iff] at hf
  obtain ⟨N, hN⟩ := hf
  let K : ℕ := max (max N ((f α₀).den))
    (f.support.erase α₀ |>.sup fun β ↦ if h : β ∈ f.support.erase α₀ then jdiff β h + 1 else 0)
  let n₀ : ℕ := idx α₀ K
  have hKn₀ : K < n₀ := lt_idx α₀ K
  have hn₀N : N ≤ n₀ := (le_trans (le_max_left _ _) (le_max_left _ _)).trans hKn₀.le
  have hsum0 := hN n₀ hn₀N
  have hterm0 : ∀ β ∈ f.support, β ≠ α₀ → divGen β (f β) n₀ = 0 := fun β hβ hne ↦ by
    simp only [divGen]
    split_ifs with hcond
    · exfalso
      obtain ⟨⟨m, _, hm⟩, _⟩ := hcond
      obtain ⟨rfl, henc⟩ := idx_eq_iff hm
      have hβe : β ∈ f.support.erase α₀ := Finset.mem_erase.mpr ⟨hne, hβ⟩
      have hlt : jdiff β hβe < K := by
        have hle : (if h : β ∈ f.support.erase α₀ then jdiff β h + 1 else 0) ≤
            (f.support.erase α₀ |>.sup fun γ ↦
              if h : γ ∈ f.support.erase α₀ then jdiff γ h + 1 else 0) :=
          Finset.le_sup (f := fun γ ↦
            if h : γ ∈ f.support.erase α₀ then jdiff γ h + 1 else 0) hβe
        simp only [hβe, ↓reduceDIte] at hle
        exact lt_of_lt_of_le (Nat.lt_succ_self _) (hle.trans (le_max_right _ _))
      exact hjdiff β hβe (encodePrefix_inj_lt henc (jdiff β hβe) hlt)
    · rfl
  have hsingle : (∑ β ∈ f.support, divGen β (f β)) n₀ = divGen α₀ (f α₀) n₀ := by
    rw [Finset.sum_apply, Finset.sum_eq_single α₀]
    · exact fun β hβ hne ↦ hterm0 β hβ hne
    · intro hnot; exact absurd hα₀ hnot
  have hn₀den : (f α₀).den ≤ n₀ :=
    (le_trans (le_max_right _ _) (le_max_left _ _)).trans hKn₀.le
  have hα₀_pos : divGen α₀ (f α₀) n₀ ≠ 0 := by
    have hidx : ∃ k ≤ n₀, n₀ = idx α₀ k := ⟨K, hKn₀.le, rfl⟩
    simp only [divGen, hidx, hn₀den, and_self, ↓reduceIte, mul_ne_zero_iff]
    refine ⟨Rat.num_ne_zero.mpr (Finsupp.mem_support_iff.mp hα₀), ?_⟩
    exact Int.natCast_ne_zero.mpr (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos n₀)
      (Nat.dvd_factorial (f α₀).den_pos hn₀den)) (f α₀).den_pos).ne'
  exact hα₀_pos (hsingle ▸ hsum0)

private lemma exists_unliftable_padicQuotHom :
    ∃ φ : (ℕ → ℤ) →+ (ℚ ⧸ ratLocalTwoInt),
      ¬ ∃ s : (ℕ → ℤ) →+ ℚ, ∀ x : ℕ → ℤ, QuotientAddGroup.mk (s x) = φ x := by
  classical
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨πseq, hπ_alg⟩ := exists_seq_padicInt_algebraicIndependent 2
  let π : ℤ_[2] := πseq 0
  have hπ : ∀ q : ℚ, (q : ℚ_[2]) ≠ (π : ℚ_[2]) := fun q hq ↦ by
    let p : MvPolynomial ℕ ℚ := MvPolynomial.X 0 - MvPolynomial.C q
    have hp0 : MvPolynomial.aeval (fun n ↦ (πseq n : ℚ_[2])) p =
        MvPolynomial.aeval (fun n ↦ (πseq n : ℚ_[2])) (0 : MvPolynomial ℕ ℚ) := by
      simp [p, π, hq]
    have hc := congrArg (MvPolynomial.eval fun _ ↦ q + 1) (hπ_alg hp0)
    simp [p] at hc
  let hinjMod : Module.Injective ℤ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) :=
    Module.Baer.injective (module_baer_padicQuot ‹_›)
  let mkSub : ℚ_[2] →+ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) :=
    QuotientAddGroup.mk' padicTwoIntAddSubgroup
  let mkFin : (ℕ → ℤ) →+ ((ℕ → ℤ) ⧸ finSuppSeqSubgroup) :=
    QuotientAddGroup.mk' finSuppSeqSubgroup
  let ψ_of : ((ℕ → Bool) → Bool) → ((ℕ → Bool) →₀ ℚ) →+ (ℚ_[2] ⧸ padicTwoIntAddSubgroup) :=
    fun ε ↦ Finsupp.liftAddHom fun α ↦
      { toFun := fun q ↦ if ε α then mkSub ((q : ℚ_[2]) * (π : ℚ_[2])) else 0
        map_zero' := by split_ifs <;> simp
        map_add' := fun q₁ q₂ ↦ by split_ifs <;> simp [Rat.cast_add, add_mul, map_add] }
  let hpair : ∀ ε : (ℕ → Bool) → Bool,
      ∃ h : ((ℕ → ℤ) ⧸ finSuppSeqSubgroup) →ₗ[ℤ] (ℚ_[2] ⧸ padicTwoIntAddSubgroup),
        ∀ x, h (evalSum.toIntLinearMap x) = (ψ_of ε).toIntLinearMap x :=
    fun ε ↦ hinjMod.out evalSum.toIntLinearMap evalSum_injective (ψ_of ε).toIntLinearMap
  let extendHom : ((ℕ → Bool) → Bool) → ((ℕ → ℤ) →+ (ℚ_[2] ⧸ padicTwoIntAddSubgroup)) :=
    fun ε ↦ (hpair ε).choose.toAddMonoidHom.comp mkFin
  have hextend_eval : ∀ (ε : (ℕ → Bool) → Bool) (α : ℕ → Bool) (q : ℚ),
      extendHom ε (divGen α q) = if ε α then mkSub ((q : ℚ_[2]) * (π : ℚ_[2])) else 0 := by
    intro ε α q
    have hspec := (hpair ε).choose_spec (Finsupp.single α q)
    have hdiv : mkFin (divGen α q) = evalSum (Finsupp.single α q) := by
      change QuotientAddGroup.mk (divGen α q) =
        (Finsupp.liftAddHom _ : ((ℕ → Bool) →₀ ℚ) →+ _) (Finsupp.single α q)
      rw [Finsupp.liftAddHom_apply_single]
      rfl
    change (hpair ε).choose (mkFin (divGen α q)) = _
    rw [hdiv]
    simpa [ψ_of] using hspec
  by_contra hno
  push Not at hno
  have hlift : ∀ ε : (ℕ → Bool) → Bool,
      ∃ s : (ℕ → ℤ) →+ ℚ, ∀ x : ℕ → ℤ, mkSub (s x : ℚ_[2]) = extendHom ε x := fun ε ↦ by
    obtain ⟨s, hs⟩ := hno (ratLocalQuotEquivPadicQuot.symm.toAddMonoidHom.comp (extendHom ε))
    refine ⟨s, fun x ↦ ?_⟩
    have h1 := congrArg ratLocalQuotEquivPadicQuot (hs x)
    simpa [ratLocalQuotEquivPadicQuot, mkSub] using h1
  choose s hs using hlift
  let a_of : ((ℕ → Bool) → Bool) → (ℕ → ℚ) := fun ε n ↦ s ε (Pi.single n 1)
  have ha_inj : Function.Injective a_of := fun ε₁ ε₂ heq ↦ by
    ext α
    have hbound : ∀ k : ℕ,
        ‖((s ε₁ (divGen α 1) - s ε₂ (divGen α 1) : ℚ) : ℚ_[2]) -
          ((if ε₁ α then (π : ℚ_[2]) else 0) - (if ε₂ α then (π : ℚ_[2]) else 0))‖ ≤
          (2 : ℝ) ^ (-k : ℤ) := fun k ↦ by
      let b : ℕ → ℤ := divGen α 1
      let yk : ℕ → ℤ := divGen α ((2 : ℚ) ^ k)⁻¹
      have hdecomp : (2 ^ k : ℕ) • yk - b =
          - ∑ n ∈ Finset.range (2 ^ k), b n • Pi.single n (1 : ℤ) := by
        ext n
        rw [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, nsmul_eq_mul, Finset.sum_apply]
        have hsum_n : (∑ i ∈ Finset.range (2 ^ k), (b i • Pi.single i (1 : ℤ)) n) =
            if n < 2 ^ k then b n else 0 := by
          simp_rw [Pi.smul_apply, zsmul_eq_mul, Pi.single_apply]
          by_cases hn : n < 2 ^ k
          · rw [Finset.sum_eq_single n]
            · simp [hn]
            · intro i _ hin; simp [hin.symm]
            · intro hnot; exact absurd (Finset.mem_range.mpr hn) hnot
          · simp only [hn, ↓reduceIte]
            rw [Finset.sum_eq_zero]
            intro i hi
            have hne : i ≠ n := fun h0 ↦ hn (h0 ▸ Finset.mem_range.mp hi)
            simp [hne.symm]
        rw [hsum_n]
        have h2q : (2 : ℚ) ^ k = ((2 ^ k : ℕ) : ℤ) := by norm_cast
        have hden_inv : (((2 : ℚ) ^ k)⁻¹).den = 2 ^ k := by
          rw [h2q, Rat.den_inv, Rat.num_intCast]; simp
        have hnum_inv : (((2 : ℚ) ^ k)⁻¹).num = 1 := by
          rw [h2q, Rat.num_inv, Rat.num_intCast]; simp
        by_cases hn : n < 2 ^ k
        · have hy0 : yk n = 0 := by
            simp only [yk, divGen, hden_inv]
            split_ifs with hcond
            · omega
            · rfl
          simp [hy0, hn]
        · simp only [hn, ↓reduceIte, neg_zero]
          have hge : 2 ^ k ≤ n := Nat.le_of_not_lt hn
          have hfac_ge : 1 ≤ n := lt_of_lt_of_le (pow_pos (by decide : 0 < 2) k) hge
          have hdvd : 2 ^ k ∣ Nat.factorial n :=
            Nat.dvd_factorial (pow_pos (by decide : 0 < 2) k) hge
          simp only [yk, b, divGen, Rat.den_one, Rat.num_one, one_mul, Nat.div_one,
            hden_inv, hnum_inv]
          by_cases hid : ∃ j ≤ n, n = idx α j
          · simp only [hid, hge, hfac_ge, and_self, ↓reduceIte]
            have hnat : 2 ^ k * (Nat.factorial n / 2 ^ k) = Nat.factorial n :=
              Nat.mul_div_cancel' hdvd
            have hint : (2 ^ k : ℤ) * ((Nat.factorial n / 2 ^ k : ℕ) : ℤ) =
                (Nat.factorial n : ℤ) := by exact_mod_cast hnat
            exact sub_eq_zero.mpr hint
          · simp [hid]
      have hterm_eps : ∀ ε : (ℕ → Bool) → Bool,
          ‖((2 : ℚ_[2]) ^ k) * (s ε yk : ℚ_[2]) - (if ε α then (π : ℚ_[2]) else 0)‖ ≤
            (2 : ℝ) ^ (-k : ℤ) := fun ε ↦ by
        let u : ℚ_[2] := if ε α then (π : ℚ_[2]) else 0
        have hu_mem : ((s ε yk : ℚ) : ℚ_[2]) - (((2 : ℚ) ^ k)⁻¹ : ℚ_[2]) * u ∈
            padicTwoIntAddSubgroup := by
          have hmk : mkSub (s ε yk : ℚ_[2]) = mkSub ((((2 : ℚ) ^ k)⁻¹ : ℚ_[2]) * u) := by
            rw [hs ε yk, hextend_eval ε α ((2 : ℚ) ^ k)⁻¹]
            by_cases hε : ε α <;> simp [u, hε, mkSub]
          change QuotientAddGroup.mk (s ε yk : ℚ_[2]) =
            QuotientAddGroup.mk ((((2 : ℚ) ^ k)⁻¹ : ℚ_[2]) * u) at hmk
          rw [eq_comm, QuotientAddGroup.eq, neg_add_eq_sub, sub_eq_neg_add, add_comm,
            ← sub_eq_add_neg] at hmk
          exact hmk
        have hnorm1 : ‖(s ε yk : ℚ_[2]) - (((2 : ℚ) ^ k)⁻¹ : ℚ_[2]) * u‖ ≤ 1 := hu_mem
        have h2p0 : ((2 : ℚ_[2]) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
        have hscale : (2 : ℚ_[2]) ^ k * (s ε yk : ℚ_[2]) - u =
            ((2 : ℕ) : ℚ_[2]) ^ k * ((s ε yk : ℚ_[2]) - (((2 : ℚ) ^ k)⁻¹ : ℚ_[2]) * u) := by
          push_cast; field_simp [h2p0]
        rw [hscale, norm_mul, norm_pow, Padic.norm_p, Nat.cast_ofNat, inv_pow, ← zpow_natCast,
          ← zpow_neg]
        exact mul_le_of_le_one_right (zpow_nonneg (by norm_num) _) hnorm1
      have hdiff_s : ∀ ε : (ℕ → Bool) → Bool,
          (2 : ℚ_[2]) ^ k * (s ε yk : ℚ_[2]) - (s ε b : ℚ_[2]) =
            - ∑ n ∈ Finset.range (2 ^ k), (b n : ℚ_[2]) * (a_of ε n : ℚ_[2]) := fun ε ↦ by
        have h0 := congrArg (s ε) hdecomp
        simp only [map_sub, map_nsmul, map_neg, map_sum, map_zsmul] at h0
        have hmap := congrArg (fun q : ℚ ↦ (q : ℚ_[2])) h0
        simp only [nsmul_eq_mul, zsmul_eq_mul, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast,
          Rat.cast_neg, Rat.cast_sum, Rat.cast_intCast] at hmap
        simpa [a_of] using hmap
      have hsum_eq :
          (∑ n ∈ Finset.range (2 ^ k), (b n : ℚ_[2]) * (a_of ε₁ n : ℚ_[2])) =
            ∑ n ∈ Finset.range (2 ^ k), (b n : ℚ_[2]) * (a_of ε₂ n : ℚ_[2]) := by
        simp_rw [heq]
      have h1 := hdiff_s ε₁
      have h2 := hdiff_s ε₂
      rw [hsum_eq] at h1
      have hd : (s ε₁ b : ℚ_[2]) - (s ε₂ b : ℚ_[2]) =
          (2 : ℚ_[2]) ^ k * (s ε₁ yk : ℚ_[2]) - (2 : ℚ_[2]) ^ k * (s ε₂ yk : ℚ_[2]) := by
        linear_combination h2 - h1
      have hcombine :
          ((s ε₁ b - s ε₂ b : ℚ) : ℚ_[2]) -
            ((if ε₁ α then (π : ℚ_[2]) else 0) - (if ε₂ α then (π : ℚ_[2]) else 0)) =
          ((2 : ℚ_[2]) ^ k * (s ε₁ yk : ℚ_[2]) - (if ε₁ α then (π : ℚ_[2]) else 0)) -
            ((2 : ℚ_[2]) ^ k * (s ε₂ yk : ℚ_[2]) - (if ε₂ α then (π : ℚ_[2]) else 0)) := by
        rw [Rat.cast_sub, hd]; ring
      rw [hcombine, sub_eq_add_neg]
      refine (Padic.nonarchimedean _ _).trans (max_le (hterm_eps ε₁) ?_)
      rw [norm_neg]
      exact hterm_eps ε₂
    have heq_p : ((s ε₁ (divGen α 1) - s ε₂ (divGen α 1) : ℚ) : ℚ_[2]) =
        (if ε₁ α then (π : ℚ_[2]) else 0) - (if ε₂ α then (π : ℚ_[2]) else 0) := by
      rw [← sub_eq_zero]
      by_contra hne
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt 2 (norm_pos_iff.mpr hne)
      exact not_lt_of_ge (hbound k) hk
    cases h1 : ε₁ α <;> cases h2 : ε₂ α
    · rfl
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, zero_sub] at heq_p
      exact absurd (by simpa [Rat.cast_neg] using congrArg Neg.neg heq_p)
        (hπ (-(s ε₁ (divGen α 1) - s ε₂ (divGen α 1))))
    · simp only [h1, h2, ↓reduceIte, Bool.false_eq_true, sub_zero] at heq_p
      exact absurd heq_p (hπ (s ε₁ (divGen α 1) - s ε₂ (divGen α 1)))
    · rfl
  have hle : #((ℕ → Bool) → Bool) ≤ #(ℕ → ℚ) := Cardinal.mk_le_of_injective ha_inj
  have hcard1 : #(ℕ → ℚ) = (2 : Cardinal.{0}) ^ ℵ₀ := by
    rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat,
      Cardinal.mk_eq_aleph0 ℚ, Cardinal.power_self_eq le_rfl]
  have hcard2 : #((ℕ → Bool) → Bool) = (2 : Cardinal.{0}) ^ ((2 : Cardinal.{0}) ^ ℵ₀) := by
    simp
  rw [hcard1, hcard2] at hle
  exact not_le_of_gt (Cardinal.cantor ((2 : Cardinal.{0}) ^ ℵ₀)) hle

/-- Example `\label{pure}` (`main.tex:439-445`): there exists a torsion-free ISI-group $G$ having
a proper non-zero pure strongly invariant subgroup $H$ that is not a direct summand of $G$. -/
theorem exists_isISI_pure_siSubgroup_not_summand :
    ∃ (G : Type) (_ : AddCommGroup G) (H : AddSubgroup G),
      IsAddTorsionFree G ∧ IsISI G ∧ IsPureSubgroup H ∧ IsStronglyInvariant H ∧
        H ≠ ⊥ ∧ H ≠ ⊤ ∧ ¬ ∃ K : AddSubgroup G, IsCompl H K := by
  obtain ⟨φ, hunlift⟩ := exists_unliftable_padicQuotHom
  refine ⟨padicPullbackGroup φ, inferInstance, padicPullbackLeftKer φ,
    inferInstance, isISI_padicPullbackGroup φ, padicPullbackLeftKer_isPureSubgroup φ,
    padicPullbackLeftKer_isStronglyInvariant φ, padicPullbackLeftKer_ne_bot φ,
    padicPullbackLeftKer_ne_top φ, padicPullbackLeftKer_not_isCompl φ hunlift⟩

end ExamplePure

end Papers.arxiv_2307_16224
