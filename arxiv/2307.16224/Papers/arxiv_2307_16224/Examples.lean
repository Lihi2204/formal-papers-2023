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

/-!
# Homogeneous Non-si-Simple ISI-Groups (Subsection 2.1, Example `\label{simplehom}`)

This module formalizes Example `\label{simplehom}` (`main.tex:391-395`) from Subsection 2.1 of
Chekhlov and Danchev (`arXiv:2307.16224`):

- Every nontrivial additive subgroup `ℤ_[p]` ($p$ prime) is si-simple (`isSISimple_padicInt`)
  and homogeneous of type `[(p ↦ 0, q ≠ p ↦ ⊤)]` (`baerType_padicInt_eq`,
  `isHomogeneous_padicInt`).
- Taking $A = \mathbb{Z}_2$ and $B = \mathrm{ratTypeSubgroup}\,\chi_2 \cong \mathbb{Z}_{(2)}$,
  we have $\mathrm{Hom}(A, B) = 0$ (`hom_padicInt_ratTypeSubgroupTwo_eq_zero`) and
  $\mathrm{Hom}(B, A) \ne 0$, so $G = \mathbb{Z}_2 \times B$ is a homogeneous torsion-free
  ISI-group that is not si-simple (`exists_isHomogeneous_isISI_not_isSISimple`,
  `exists_isHomogeneous_not_isSISimple`).

## Source correspondence

- `main.tex` (`arXiv:2307.16224`):
  - Subsection 2.1, Example `\label{simplehom}` (L391–395):
    `exists_isHomogeneous_isISI_not_isSISimple`, `exists_isHomogeneous_not_isSISimple`

## Formalization Notes

None (see `PureSIExample.lean` and `README.md#formalization-notes` for Example `\label{pure}`).
-/

public section

namespace Papers.arxiv_2307_16224

section Helpers

/-- Characteristic sequence zero at a prime `p` and `⊤` everywhere else. -/
def charSingleZero (p : ℕ) : CharacteristicSeq :=
  fun q ↦ if q.1 = p then 0 else ⊤

private lemma exists_mem_ne_zero_of_ne_bot {G : Type*} [AddCommGroup G] {H : AddSubgroup G}
    (h : H ≠ ⊥) : ∃ x ∈ H, x ≠ 0 := by
  by_contra hno; push Not at hno; exact h (eq_bot_iff.mpr fun x hx ↦ hno x hx)

private lemma padic_norm_natCast_eq_one_of_ne {p q : ℕ} [hp : Fact p.Prime] (hq : q.Prime)
    (hqp : q ≠ p) : ‖(q : ℤ_[p])‖ = 1 :=
  PadicInt.norm_natCast_eq_one_iff.mpr ((hp.1.coprime_iff_not_dvd).mpr fun hd ↦
    hqp ((Nat.prime_dvd_prime_iff_eq hp.1 hq).mp hd).symm)

private lemma padic_norm_mem_ratTypeTwo_le_one {q : ℚ}
    (hq : q ∈ ratTypeSubgroup (charSingleZero 2)) :
    ‖(q : ℚ_[2])‖ ≤ 1 := by
  have hnd : ¬ (2 ∣ q.den) := by
    have h2 := (mem_ratTypeSubgroup_iff (charSingleZero 2) q).mp hq ⟨2, Nat.prime_two⟩
      (by simp [charSingleZero])
    simpa [charSingleZero] using h2
  have hcop : Nat.Coprime 2 q.den := Nat.prime_two.coprime_iff_not_dvd.mpr hnd
  have hden : ‖(q.den : ℚ_[2])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  have hnum : ‖(q.num : ℚ_[2])‖ ≤ 1 := by
    simpa only [PadicInt.norm_intCast_eq_padic_norm] using (q.num : ℤ_[2]).norm_le_one
  have hqeq : (q : ℚ_[2]) = (q.num : ℚ_[2]) / (q.den : ℚ_[2]) := by
    conv_lhs => rw [← Rat.num_div_den q]
    push_cast; rfl
  rw [hqeq, norm_div, hden, div_one]
  exact hnum

private lemma eq_mul_one_of_addMonoidHom_padicInt (p : ℕ) [hp : Fact p.Prime]
    (g : ℤ_[p] →+ ℤ_[p]) (x : ℤ_[p]) : g x = g 1 * x := by
  suffices hnorm : ∀ n : ℕ, ‖((g x - g 1 * x : ℤ_[p]) : ℚ_[p])‖ ≤ (p : ℝ) ^ (-n : ℤ) by
    have h0 : g x - g 1 * x = 0 := by
      by_contra hne
      have hne' : ((g x - g 1 * x : ℤ_[p]) : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hne
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (norm_pos_iff.mpr hne')
      exact not_lt_of_ge (hnorm k) hk
    exact sub_eq_zero.mp h0
  intro n
  let m : ℤ := ((x.toZModPow n).val : ℤ)
  have hker : x - (m : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ n} := by
    rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_intCast]
    simp [m]
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.mp hker
  have hx_eq : x = (m : ℤ_[p]) + (p : ℤ_[p]) ^ n * y := sub_eq_iff_eq_add'.mp hy
  have hgm : g (m : ℤ_[p]) = (m : ℤ_[p]) * g 1 := by
    calc g (m : ℤ_[p]) = g (m • (1 : ℤ_[p])) := by rw [zsmul_one]
      _ = m • g 1 := map_zsmul g m 1
      _ = (m : ℤ_[p]) * g 1 := zsmul_eq_mul (g 1) m
  have hpn_g : ∀ z : ℤ_[p], g ((p : ℤ_[p]) ^ n * z) = (p : ℤ_[p]) ^ n * g z := fun z ↦ by
    have hmul : (p : ℤ_[p]) ^ n * z = (p ^ n : ℕ) • z := by
      rw [nsmul_eq_mul, Nat.cast_pow]
    rw [hmul, map_nsmul, nsmul_eq_mul, Nat.cast_pow]
  have hdiff : g x - g 1 * x = (p : ℤ_[p]) ^ n * (g y - g 1 * y) := by
    calc g x - g 1 * x
        = g ((m : ℤ_[p]) + (p : ℤ_[p]) ^ n * y) - g 1 * ((m : ℤ_[p]) + (p : ℤ_[p]) ^ n * y) := by
            conv_lhs => rw [hx_eq]
      _ = (m : ℤ_[p]) * g 1 + (p : ℤ_[p]) ^ n * g y -
            (g 1 * (m : ℤ_[p]) + g 1 * ((p : ℤ_[p]) ^ n * y)) := by
            rw [map_add, hgm, hpn_g, mul_add]
      _ = (p : ℤ_[p]) ^ n * (g y - g 1 * y) := by ring
  rw [hdiff, PadicInt.coe_mul, norm_mul, PadicInt.coe_pow, PadicInt.coe_natCast, norm_pow,
    Padic.norm_p, inv_pow, ← zpow_natCast, ← zpow_neg]
  exact mul_le_of_le_one_right (zpow_nonneg (by exact_mod_cast hp.1.pos.le) _)
    (g y - g 1 * y).norm_le_one

end Helpers

section ExampleSimpleHom

/-- The $p$-adic integers $\mathbb{Z}_p$ ($p$ prime) are si-simple (`main.tex:391-395`). -/
theorem isSISimple_padicInt (p : ℕ) [hp : Fact p.Prime] : IsSISimple ℤ_[p] := by
  classical
  refine ⟨inferInstance, fun S hS ↦ ?_⟩
  by_cases hSb : S = ⊥
  · exact Or.inl hSb
  · right
    have hex : ∃ n : ℕ, ∃ s ∈ S, s ≠ 0 ∧ PadicInt.valuation s = n := by
      obtain ⟨s, hsS, hs0⟩ := exists_mem_ne_zero_of_ne_bot hSb
      exact ⟨s.valuation, s, hsS, hs0, rfl⟩
    let n₀ := Nat.find hex
    obtain ⟨s₀, hs₀S, hs₀0, hs₀v⟩ := Nat.find_spec hex
    have hs₀_min : ∀ s ∈ S, s ≠ 0 → n₀ ≤ s.valuation := fun s hsS hs0 ↦
      Nat.find_min' hex ⟨s, hsS, hs0, rfl⟩
    have hs₀_coe0 : (s₀ : ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hs₀0
    have hs₀_norm : ‖(s₀ : ℚ_[p])‖ = (p : ℝ) ^ (-n₀ : ℤ) := by
      rw [PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation hs₀0, hs₀v]
    rw [eq_top_iff]; intro y _
    have hnorm_le : ∀ s : S, ‖((s.1 : ℤ_[p]) : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p])‖ ≤ 1 := by
      intro ⟨s, hsS⟩
      by_cases hs0 : s = 0
      · simp [hs0]
      · have hsn : ‖(s : ℚ_[p])‖ ≤ ‖(s₀ : ℚ_[p])‖ := by
          rw [PadicInt.norm_coe, PadicInt.norm_eq_zpow_neg_valuation hs0, hs₀_norm]
          exact zpow_le_zpow_right₀ (by exact_mod_cast hp.1.one_lt.le)
            (Int.neg_le_neg (Int.ofNat_le.mpr (hs₀_min s hsS hs0)))
        have hdiv : ‖(s : ℚ_[p]) / (s₀ : ℚ_[p])‖ ≤ 1 := by
          rw [norm_div, div_le_one (norm_pos_iff.mpr hs₀_coe0)]; exact hsn
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) hdiv).trans y.norm_le_one
    let ψ : S →+ ℤ_[p] :=
      { toFun := fun s ↦ ⟨((s.1 : ℤ_[p]) : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p]), hnorm_le s⟩
        map_zero' := PadicInt.ext (by simp)
        map_add' := fun a b ↦ PadicInt.ext (by
          change (((a.1 + b.1 : ℤ_[p]) : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p])) =
            ((a.1 : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p])) +
            ((b.1 : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p]))
          rw [PadicInt.coe_add]; ring) }
    have hψs₀ : ψ ⟨s₀, hs₀S⟩ = y := PadicInt.ext (by
      change ((s₀ : ℚ_[p]) / (s₀ : ℚ_[p]) * (y : ℚ_[p])) = (y : ℚ_[p])
      rw [div_self hs₀_coe0, one_mul])
    exact hψs₀ ▸ (isStronglyInvariant_iff S).mp hS ψ ⟨s₀, hs₀S⟩

/-- Every nonzero element of $\mathbb{Z}_p$ has Baer type `[(p ↦ 0, q ≠ p ↦ ⊤)]`, so
$\mathbb{Z}_p$ is homogeneous (`main.tex:391-395`). -/
theorem baerType_padicInt_eq (p : ℕ) [hp : Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) :
    baerType ℤ_[p] x = Quotient.mk characteristicSetoid (charSingleZero p) := by
  apply Quotient.sound
  have hodd : ∀ q : Nat.Primes, q.1 ≠ p → pHeight ℤ_[p] q.1 x = ⊤ := fun q hqp ↦ by
    rw [pHeight_eq_top_iff]; intro k
    have hnorm : ‖((q.1 ^ k : ℕ) : ℤ_[p])‖ = 1 := by
      rw [Nat.cast_pow, norm_pow, padic_norm_natCast_eq_one_of_ne q.2 hqp, one_pow]
    obtain ⟨u, hu⟩ := PadicInt.isUnit_iff.mpr hnorm
    refine ⟨(u⁻¹ : (ℤ_[p])ˣ) • x, ?_⟩
    rw [nsmul_eq_mul, Units.smul_def, smul_eq_mul, ← hu, ← mul_assoc, Units.mul_inv, one_mul]
  have hp_fin : pHeight ℤ_[p] p x ≤ (x.valuation : ℕ∞) := by
    refine sSup_le fun n hn ↦ ?_
    by_contra hgt; rw [not_le] at hgt
    obtain ⟨g, hg⟩ := hn (x.valuation + 1) (Order.add_one_le_of_lt hgt)
    have hnorm_eq : ‖x‖ = ‖((p : ℤ_[p]) ^ (x.valuation + 1) * g)‖ := by
      have hg' : (p : ℤ_[p]) ^ (x.valuation + 1) * g = x := by
        simpa [nsmul_eq_mul] using hg
      rw [hg']
    rw [PadicInt.norm_eq_zpow_neg_valuation hx, norm_mul, PadicInt.norm_p_pow] at hnorm_eq
    have hle : (p : ℝ) ^ (-(x.valuation : ℤ)) ≤ (p : ℝ) ^ (-(x.valuation + 1 : ℕ) : ℤ) := by
      rw [hnorm_eq]
      exact mul_le_of_le_one_right (zpow_nonneg (by positivity) _) g.norm_le_one
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.one_lt
    have hexp : (-(x.valuation : ℤ)) ≤ -((x.valuation + 1 : ℕ) : ℤ) :=
      (zpow_le_zpow_iff_right₀ hp1).mp hle
    omega
  refine ⟨((Set.finite_singleton (⟨p, hp.1⟩ : Nat.Primes)).subset fun q hq ↦ ?_), fun q ↦ ?_⟩
  · by_contra hne
    have hqp : q.1 ≠ p := fun h ↦ hne (Set.mem_singleton_iff.mpr (Subtype.ext h))
    exact hq ((hodd q hqp).trans (by simp [charSingleZero, hqp]))
  · by_cases hqp : q.1 = p
    · rw [characteristicSeq_apply, hqp]
      have hne_top : pHeight ℤ_[p] p x ≠ ⊤ := fun ht ↦ by
        rw [ht] at hp_fin; exact absurd hp_fin (not_le_of_gt (ENat.natCast_lt_top x.valuation))
      simp [charSingleZero, hqp, hne_top]
    · simp [characteristicSeq_apply, hodd q hqp, charSingleZero, hqp]

/-- $\mathbb{Z}_p$ is homogeneous (`main.tex:391-395`). -/
theorem isHomogeneous_padicInt (p : ℕ) [Fact p.Prime] : IsHomogeneous ℤ_[p] :=
  ⟨inferInstance, inferInstance, fun a b ha hb ↦ by
    rw [baerType_padicInt_eq p ha, baerType_padicInt_eq p hb]⟩

private noncomputable def ratTypeTwoToPadic :
    ratTypeSubgroup (charSingleZero 2) →+ ℤ_[2] :=
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  { toFun := fun b ↦ ⟨(b.1 : ℚ_[2]), padic_norm_mem_ratTypeTwo_le_one b.2⟩
    map_zero' := PadicInt.ext (by simp)
    map_add' := fun a b ↦ PadicInt.ext (by
      let za : ℤ_[2] := ⟨(a.1 : ℚ_[2]), padic_norm_mem_ratTypeTwo_le_one a.2⟩
      let zb : ℤ_[2] := ⟨(b.1 : ℚ_[2]), padic_norm_mem_ratTypeTwo_le_one b.2⟩
      have h1 : ((za + zb : ℤ_[2]) : ℚ_[2]) = (a.1 : ℚ_[2]) + (b.1 : ℚ_[2]) :=
        PadicInt.coe_add za zb
      exact (by simp : (((a + b).1 : ℚ) : ℚ_[2]) =
        (a.1 : ℚ_[2]) + (b.1 : ℚ_[2])).trans h1.symm) }

/-- Every additive homomorphism $\mathbb{Z}_2 \to^+ \mathrm{ratTypeSubgroup}\,\chi_2$ is zero. -/
theorem hom_padicInt_ratTypeSubgroupTwo_eq_zero
    (φ : ℤ_[2] →+ ratTypeSubgroup (charSingleZero 2)) : φ = 0 := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_contra hne
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ℤ_[2], φ x₀ ≠ 0 := by
    by_contra hno; push Not at hno; exact hne (DFunLike.ext _ _ hno)
  let ι : ratTypeSubgroup (charSingleZero 2) →+ ℤ_[2] := ratTypeTwoToPadic
  let ψ : ratTypeSubgroup (charSingleZero 2) →+ ℤ_[2] :=
    { toFun := fun b ↦ ι b * x₀
      map_zero' := by simp
      map_add' := fun a b ↦ by simp [map_add, add_mul] }
  let g : ℤ_[2] →+ ℤ_[2] := ψ.comp φ
  have hx₀0 : x₀ ≠ 0 := fun h0 ↦ hx₀ (by rw [h0, map_zero])
  have hι0 : ι (φ x₀) ≠ 0 := fun h0 ↦ by
    have h0' := congrArg (fun z : ℤ_[2] ↦ (z : ℚ_[2])) h0
    change (((φ x₀ : ℚ) : ℚ_[2])) = 0 at h0'
    exact hx₀ (Subtype.ext (Rat.cast_injective h0'))
  have hg1 : g 1 ≠ 0 := fun h0 ↦ by
    have hgx₀ : g x₀ = 0 := by rw [eq_mul_one_of_addMonoidHom_padicInt 2 g x₀, h0, zero_mul]
    exact mul_ne_zero hι0 hx₀0 hgx₀
  have hginj : Function.Injective g := fun a b hab ↦ by
    rw [eq_mul_one_of_addMonoidHom_padicInt 2 g a,
      eq_mul_one_of_addMonoidHom_padicInt 2 g b] at hab
    exact mul_left_cancel₀ hg1 hab
  have hφinj : Function.Injective φ := fun a b hab ↦ hginj (congrArg ψ hab)
  exact PadicInt.not_countable 2 (hφinj.countable)

private lemma pHeight_prod (A B : Type*) [AddCommGroup A] [AddCommGroup B] (p : ℕ) (a : A) (b : B) :
    pHeight (A × B) p (a, b) = min (pHeight A p a) (pHeight B p b) := by
  refine le_antisymm (le_min ?_ ?_) (le_sSup fun k hk ↦ ?_)
  · refine sSup_le fun n hn ↦ le_sSup fun k hk ↦ ?_
    obtain ⟨⟨ga, _⟩, hga⟩ := hn k hk
    exact ⟨ga, congrArg Prod.fst hga⟩
  · refine sSup_le fun n hn ↦ le_sSup fun k hk ↦ ?_
    obtain ⟨⟨_, gb⟩, hgb⟩ := hn k hk
    exact ⟨gb, congrArg Prod.snd hgb⟩
  · obtain ⟨ga, hga⟩ := (coe_le_pHeight_iff p a k).mp (le_trans hk (min_le_left _ _))
    obtain ⟨gb, hgb⟩ := (coe_le_pHeight_iff p b k).mp (le_trans hk (min_le_right _ _))
    exact ⟨(ga, gb), Prod.ext hga hgb⟩

private lemma baerType_ratTypeTwo {b : ratTypeSubgroup (charSingleZero 2)} (hb : b ≠ 0) :
    baerType (ratTypeSubgroup (charSingleZero 2)) b =
      Quotient.mk characteristicSetoid (charSingleZero 2) :=
  baerType_ratTypeSubgroup_eq (charSingleZero 2) hb

/-- Example `\label{simplehom}` (`main.tex:391-395`): there exists a homogeneous torsion-free
ISI-group that is not si-simple, witnessed by
$\mathbb{Z}_2 \times \mathrm{ratTypeSubgroup}\,\chi_2$. -/
theorem exists_isHomogeneous_isISI_not_isSISimple :
    ∃ (G : Type) (_ : AddCommGroup G), IsHomogeneous G ∧ IsISI G ∧ ¬ IsSISimple G := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let A := ℤ_[2]
  let B := ratTypeSubgroup (charSingleZero 2)
  let G := A × B
  let A' : AddSubgroup G := (⊤ : AddSubgroup A).map (AddMonoidHom.inl A B)
  let B' : AddSubgroup G := (⊤ : AddSubgroup B).map (AddMonoidHom.inr A B)
  have hAB : IsCompl A' B' := by
    rw [isCompl_iff]
    refine ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun ⟨a, b⟩ ⟨⟨_, _, ha⟩, ⟨_, _, hb⟩⟩ ↦
        Prod.ext (congrArg Prod.fst hb).symm (congrArg Prod.snd ha).symm),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦
        AddSubgroup.mem_sup.mpr ⟨(a, 0), ⟨a, trivial, rfl⟩, (0, b), ⟨b, trivial, rfl⟩,
          Prod.ext (add_zero a) (zero_add b)⟩)⟩
  have hA'b : A' ≠ ⊥ := fun hbot ↦ by
    have hm : ((1 : A), (0 : B)) ∈ A' := ⟨1, trivial, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hm; exact one_ne_zero (congrArg Prod.fst hm)
  have hB'b : B' ≠ ⊥ := fun hbot ↦ by
    have hm : ((0 : A), (⟨1, one_mem_ratTypeSubgroup _⟩ : B)) ∈ B' := ⟨_, trivial, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hm
    exact one_ne_zero (congrArg (fun p : G ↦ (p.2 : ℚ)) hm)
  have hA't : A' ≠ ⊤ := fun htop ↦
    hB'b (eq_bot_iff.mpr fun b hb ↦ hAB.disjoint.le_bot ⟨htop ▸ trivial, hb⟩)
  let eA : A ≃+ A' :=
    { toFun := fun a ↦ ⟨(a, 0), a, trivial, rfl⟩, invFun := fun x ↦ x.1.1,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨_, _, _, ha⟩ ↦ by cases ha; exact Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero (0 : B)).symm) }
  let eB : B ≃+ B' :=
    { toFun := fun b ↦ ⟨(0, b), b, trivial, rfl⟩, invFun := fun x ↦ x.1.2,
      left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨_, _, _, hb⟩ ↦ by cases hb; exact Subtype.ext rfl,
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero (0 : A)).symm rfl) }
  have hA'si : IsStronglyInvariant A' := by
    rw [isStronglyInvariant_iff]; rintro φ ⟨_, a, _, rfl⟩
    let hφB : A →+ B := (AddMonoidHom.snd A B).comp (φ.comp eA.toAddMonoidHom)
    have h0 : hφB a = 0 := DFunLike.congr_fun (hom_padicInt_ratTypeSubgroupTwo_eq_zero hφB) a
    refine ⟨(φ ⟨(a, 0), a, trivial, rfl⟩).1, trivial, Prod.ext rfl ?_⟩
    exact h0.symm
  have hA'fi : IsFullyInvariant A' := hA'si.isFullyInvariant
  have hA'sis : IsSISimple A' := (isSISimple_padicInt 2).congr eA
  have hB'sis : IsSISimple B' := (isSISimple_ratTypeSubgroup (charSingleZero 2)).congr eB
  let fBA : B' →+ A' :=
    { toFun := fun b ↦ ⟨(ratTypeTwoToPadic b.1.2, 0), _, trivial, rfl⟩
      map_zero' := Subtype.ext (Prod.ext (map_zero ratTypeTwoToPadic) rfl)
      map_add' := fun a b ↦ Subtype.ext (Prod.ext
        (map_add ratTypeTwoToPadic a.1.2 b.1.2) (add_zero (0 : B)).symm) }
  have hfBA : fBA ≠ 0 := fun h0 ↦ by
    have hv := DFunLike.congr_fun h0 (eB ⟨1, one_mem_ratTypeSubgroup _⟩)
    have hv1 := congrArg (fun x : A' ↦ ((x.1.1 : ℤ_[2]) : ℚ_[2])) hv
    change (((1 : ℚ) : ℚ_[2])) = 0 at hv1
    exact absurd hv1 (by simp)
  have hGisi : IsISI G :=
    (isISI_prod_iff_of_isFullyInvariant hAB hA'b hB'b hA'fi).mpr ⟨hA'sis, hB'sis, fBA, hfBA⟩
  have hGnot : ¬ IsSISimple G := fun hsis ↦ by
    rcases hsis.2 A' hA'si with hbot | htop
    · exact hA'b hbot
    · exact hA't htop
  have hGtf : IsAddTorsionFree G := by
    refine ⟨fun _ hn _ _ _ h ↦ ?_⟩
    exact Prod.ext
      ((inferInstance : IsAddTorsionFree A).eq_of_nsmul_eq_nsmul_of_addCommute hn
        (AddCommute.all _ _) (congrArg Prod.fst h))
      ((inferInstance : IsAddTorsionFree B).eq_of_nsmul_eq_nsmul_of_addCommute hn
        (AddCommute.all _ _) (congrArg Prod.snd h))
  have htype : ∀ x : G, x ≠ 0 →
      baerType G x = Quotient.mk characteristicSetoid (charSingleZero 2) := by
    intro ⟨a, b⟩ hx
    dsimp only [G] at hx ⊢
    apply Quotient.sound
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := fun hb0 ↦ hx (Prod.ext rfl hb0)
      have hseq : characteristicSeq (A × B) ((0 : A), b) = characteristicSeq B b := by
        ext q; simp [characteristicSeq_apply, pHeight_prod, pHeight_zero]
      rw [hseq]
      exact Quotient.exact (baerType_ratTypeTwo hb)
    · by_cases hb : b = 0
      · subst hb
        have hseq : characteristicSeq (A × B) (a, (0 : B)) = characteristicSeq A a := by
          ext q; simp [characteristicSeq_apply, pHeight_prod, pHeight_zero]
        rw [hseq]
        exact Quotient.exact (baerType_padicInt_eq 2 ha)
      · have hha := Quotient.exact (baerType_padicInt_eq 2 ha)
        have hhb := Quotient.exact (baerType_ratTypeTwo hb)
        refine ⟨(hha.1.union hhb.1).subset fun q hq ↦ ?_, fun q ↦ ?_⟩
        · simp only [Set.mem_ofPred_eq, Set.mem_union, characteristicSeq_apply, pHeight_prod]
            at hq ⊢
          by_contra hno; push Not at hno
          exact hq (by rw [hno.1, hno.2, min_self])
        · simp only [characteristicSeq_apply, pHeight_prod, min_eq_top]
          exact ⟨fun ⟨htA, _⟩ ↦ (hha.2 q).mp htA, fun htop ↦
            ⟨(hha.2 q).mpr htop, (hhb.2 q).mpr htop⟩⟩
  exact ⟨G, inferInstance, ⟨inferInstance, hGtf, fun x y hx hy ↦
    (htype x hx).trans (htype y hy).symm⟩, hGisi, hGnot⟩

/-- Restated literal form of Example `\label{simplehom}` (`main.tex:391-395`): there exists a
non-si-simple homogeneous torsion-free abelian group. -/
theorem exists_isHomogeneous_not_isSISimple :
    ∃ (G : Type) (_ : AddCommGroup G), IsHomogeneous G ∧ ¬ IsSISimple G :=
  let ⟨G, inst, hhom, _, hnot⟩ := exists_isHomogeneous_isISI_not_isSISimple
  ⟨G, inst, hhom, hnot⟩

end ExampleSimpleHom

end Papers.arxiv_2307_16224
