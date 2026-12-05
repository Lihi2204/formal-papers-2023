module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Ruszil, "Asymmetric Cryptosystem
   Using Careful Synchronization", arXiv:2302.01225, https://arxiv.org/abs/2302.01225. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_01225/README.md.
-/

public import Papers.arxiv_2302_01225.PSPACEHardness
public import Papers.arxiv_2302_01225.PSPACEMembership
import CslibFrontier.Computability.Complexity.Problems.SelfClosingDoor.Completeness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Captured
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# `PSPACE`-Completeness of Binary PFA Careful Synchronization (Vorel 2016)

This module proves polynomial-time computability of the `SelfClosingDoor → BinaryCarefulSync`
reduction (`reduceSCD_polyTime`) and combines `binaryCarefulSync_mem_PSPACE` with
`binaryCarefulSync_pspaceHard` to establish Vorel's theorem recalled in Section 2
(`main.tex:146-148`) of Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*
(`arXiv:2302.01225`).

## Main results

* `Papers.arxiv_2302_01225.binaryCarefulSync_pspaceHard`: `PSPACE`-hardness of binary PFA
  careful synchronization.
* `Papers.arxiv_2302_01225.vorel_pspaceComplete`: full unconditional `PSPACE`-completeness of
  checking whether a binary-alphabet (`|Σ| = 2`) PFA is carefully synchronizing
  (`main.tex:146-148`).

## References

* V. Vorel, *Subset synchronization and careful synchronization of binary finite automata*,
  Int. J. Found. Comput. Sci. 27 (2016), 557–578.
* Jakub Ruszil, *Asymmetric Cryptosystem Using Careful Synchronization*, `arXiv:2302.01225`,
  Section 2, Theorem (`main.tex:146-148`).
-/

public section

namespace Papers.arxiv_2302_01225

open Turing.MultiTapeTM
open Cslib.Complexity
open Cslib.Complexity.SelfClosingDoor

private theorem scdLocs_polyTime :
    ComputableInPolyTime scdLocs encInstance (encList encNat) := by
  have hflat : ComputableInPolyTime
      (fun I : Instance =>
        I.doors.flatMap fun d => [d.zero.source, d.zero.target, d.one.source, d.one.target])
      encInstance (encList encNat) := by
    apply ComputableInPolyTime.flatMapWithInput (by fun_prop)
    have hd : ComputableInPolyTime (fun p : Instance × Door => p.2)
        (encPair encInstance encDoor) encDoor := by fun_prop
    have hz : ComputableInPolyTime (fun p : Instance × Door => p.2.zero)
        (encPair encInstance encDoor) encTunnel := encDoor_zero_polyTime hd
    have ho : ComputableInPolyTime (fun p : Instance × Door => p.2.one)
        (encPair encInstance encDoor) encTunnel := encDoor_one_polyTime hd
    exact ComputableInPolyTime.cons' (encTunnel_source_polyTime hz)
      (ComputableInPolyTime.cons' (encTunnel_target_polyTime hz)
        (ComputableInPolyTime.cons' (encTunnel_source_polyTime ho)
          (ComputableInPolyTime.cons' (encTunnel_target_polyTime ho) (.const []))))
  exact ComputableInPolyTime.cons' (encInstance_start_polyTime .id')
    (ComputableInPolyTime.cons' (encInstance_target_polyTime .id') hflat)

private theorem scdDoorRow_polyTime (b' : Bool) :
    ComputableInPolyTime
      (fun x : Instance × (Door × ℕ) =>
        scdDoorRow (scdLocs x.1).length x.1.doors.length x.2.2 x.2.1.initial b' x.1.doors.zipIdx)
      (encPair encInstance (encPair encDoor encUnary)) (encList (encOption encUnary)) := by
  have hI : ComputableInPolyTime (fun x : Instance × (Door × ℕ) => x.1)
      (encPair encInstance (encPair encDoor encUnary)) encInstance := by fun_prop
  have hdj : ComputableInPolyTime (fun x : Instance × (Door × ℕ) => x.2.1)
      (encPair encInstance (encPair encDoor encUnary)) encDoor := by fun_prop
  have hj : ComputableInPolyTime (fun x : Instance × (Door × ℕ) => x.2.2)
      (encPair encInstance (encPair encDoor encUnary)) encUnary := by fun_prop
  have hL : ComputableInPolyTime (fun I : Instance => (scdLocs I).length) encInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp scdLocs_polyTime
  have hdoors : ComputableInPolyTime Instance.doors encInstance (encList encDoor) := by fun_prop
  have hd : ComputableInPolyTime (fun I : Instance => I.doors.length) encInstance encUnary :=
    (ComputableInPolyTime.length_list encDoor).comp hdoors
  have hsink : ComputableInPolyTime
      (fun I : Instance => (scdLocs I).length + 2 * I.doors.length) encInstance encUnary :=
    .unary_add' hL (.unary_mul' (.const 2) hd)
  have hzip : ComputableInPolyTime (fun I : Instance => I.doors.zipIdx)
      encInstance (encList (encPair encDoor encUnary)) :=
    (ComputableInPolyTime.zipIdx encDoor).comp hdoors
  have hbase : ComputableInPolyTime
      (fun x : Instance × (Door × ℕ) => (scdLocs x.1).length + 2 * x.2.2)
      (encPair encInstance (encPair encDoor encUnary)) encUnary :=
    .unary_add' (hL.comp hI) (.unary_mul' (.const 2) hj)
  have hrst : ComputableInPolyTime
      (fun x : Instance × (Door × ℕ) =>
        some ((scdLocs x.1).length + 2 * x.2.2 + x.2.1.initial.toNat))
      (encPair encInstance (encPair encDoor encUnary)) (encOption encUnary) :=
    (ComputableInPolyTime.optionSome encUnary).comp
      (.unary_add' hbase (ComputableInPolyTime.bool_toUnary.comp (encDoor_initial_polyTime hdj)))
  have hacc : ComputableInPolyTime
      (fun x : Instance × (Door × ℕ) => some ((scdLocs x.1).length + 2 * x.1.doors.length))
      (encPair encInstance (encPair encDoor encUnary)) (encOption encUnary) :=
    (ComputableInPolyTime.optionSome encUnary).comp (hsink.comp hI)
  have htail : ComputableInPolyTime
      (fun x : Instance × (Door × ℕ) =>
        x.1.doors.zipIdx.flatMap fun pi =>
          if b' then
            [ if x.2.2 == pi.2 then none else some ((scdLocs x.1).length + 2 * x.2.2 + 1),
              if x.2.2 == pi.2 then some ((scdLocs x.1).length + 2 * x.2.2)
                else some ((scdLocs x.1).length + 2 * x.2.2 + 1) ]
          else
            [ if x.2.2 == pi.2 then some ((scdLocs x.1).length + 2 * x.2.2 + 1)
                else some ((scdLocs x.1).length + 2 * x.2.2),
              if x.2.2 == pi.2 then none else some ((scdLocs x.1).length + 2 * x.2.2) ])
      (encPair encInstance (encPair encDoor encUnary)) (encList (encOption encUnary)) := by
    apply ComputableInPolyTime.flatMapWithInput (hzip.comp hI)
    have hx : ComputableInPolyTime (fun y : (Instance × (Door × ℕ)) × (Door × ℕ) => y.1)
        (encPair (encPair encInstance (encPair encDoor encUnary)) (encPair encDoor encUnary))
        (encPair encInstance (encPair encDoor encUnary)) := by fun_prop
    have hi : ComputableInPolyTime (fun y : (Instance × (Door × ℕ)) × (Door × ℕ) => y.2.2)
        (encPair (encPair encInstance (encPair encDoor encUnary)) (encPair encDoor encUnary))
        encUnary := by fun_prop
    have hcond : ComputableInPolyTime
        (fun y : (Instance × (Door × ℕ)) × (Door × ℕ) => decide (y.1.2.2 = y.2.2))
        (encPair (encPair encInstance (encPair encDoor encUnary)) (encPair encDoor encUnary))
        encBool := (hj.comp hx).decide_eq' hi
    have hb0 := (ComputableInPolyTime.optionSome encUnary).comp (hbase.comp hx)
    have hb1 := (ComputableInPolyTime.optionSome encUnary).comp
      (.unary_add' (hbase.comp hx) (.const 1))
    cases b'
    · exact ComputableInPolyTime.cons'
        ((hcond.ite hb1 hb0).of_enc_eq fun y => by simp [beq_iff_eq])
        (ComputableInPolyTime.cons'
          ((hcond.ite (.const none) hb0).of_enc_eq fun y => by simp [beq_iff_eq]) (.const []))
    · exact ComputableInPolyTime.cons'
        ((hcond.ite (.const none) hb1).of_enc_eq fun y => by simp [beq_iff_eq])
        (ComputableInPolyTime.cons'
          ((hcond.ite hb0 hb1).of_enc_eq fun y => by simp [beq_iff_eq]) (.const []))
  exact ComputableInPolyTime.cons' hrst (ComputableInPolyTime.cons' hacc htail)

private theorem scdRows_polyTime :
    ComputableInPolyTime scdRows encInstance (encList (encList (encOption encUnary))) := by
  have hlocs := scdLocs_polyTime
  have hL : ComputableInPolyTime (fun I : Instance => (scdLocs I).length) encInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hlocs
  have hdoors : ComputableInPolyTime Instance.doors encInstance (encList encDoor) := by fun_prop
  have hd : ComputableInPolyTime (fun I : Instance => I.doors.length) encInstance encUnary :=
    (ComputableInPolyTime.length_list encDoor).comp hdoors
  have hsink : ComputableInPolyTime
      (fun I : Instance => (scdLocs I).length + 2 * I.doors.length) encInstance encUnary :=
    .unary_add' hL (.unary_mul' (.const 2) hd)
  have hzip : ComputableInPolyTime (fun I : Instance => I.doors.zipIdx)
      encInstance (encList (encPair encDoor encUnary)) :=
    (ComputableInPolyTime.zipIdx encDoor).comp hdoors
  have hlocRows : ComputableInPolyTime
      (fun I : Instance =>
        (scdLocs I).map fun locVal =>
          some 0 ::
          (if locVal == I.target then some ((scdLocs I).length + 2 * I.doors.length) else none) ::
          I.doors.zipIdx.flatMap fun p =>
            [ if locVal == p.1.zero.source then some ((scdLocs I).idxOf p.1.zero.target) else none,
              if locVal == p.1.one.source then some ((scdLocs I).idxOf p.1.one.target) else none ])
      encInstance (encList (encList (encOption encUnary))) := by
    apply ComputableInPolyTime.mapWithInput hlocs
    have hI : ComputableInPolyTime (fun x : Instance × ℕ => x.1)
        (encPair encInstance encNat) encInstance := by fun_prop
    have hlv : ComputableInPolyTime (fun x : Instance × ℕ => x.2)
        (encPair encInstance encNat) encNat := by fun_prop
    have hacc : ComputableInPolyTime
        (fun x : Instance × ℕ =>
          if x.2 == x.1.target then some ((scdLocs x.1).length + 2 * x.1.doors.length) else none)
        (encPair encInstance encNat) (encOption encUnary) := by
      have hcond : ComputableInPolyTime (fun x : Instance × ℕ => decide (x.2 = x.1.target))
          (encPair encInstance encNat) encBool :=
        hlv.decide_eq' (encInstance_target_polyTime hI)
      exact (hcond.ite ((ComputableInPolyTime.optionSome encUnary).comp (hsink.comp hI))
        (.const none)).of_enc_eq fun x => by simp [beq_iff_eq]
    have hmoves : ComputableInPolyTime
        (fun x : Instance × ℕ =>
          x.1.doors.zipIdx.flatMap fun p =>
            [ if x.2 == p.1.zero.source then some ((scdLocs x.1).idxOf p.1.zero.target) else none,
              if x.2 == p.1.one.source then some ((scdLocs x.1).idxOf p.1.one.target) else none ])
        (encPair encInstance encNat) (encList (encOption encUnary)) := by
      apply ComputableInPolyTime.flatMapWithInput (hzip.comp hI)
      have hI' : ComputableInPolyTime (fun y : (Instance × ℕ) × (Door × ℕ) => y.1.1)
          (encPair (encPair encInstance encNat) (encPair encDoor encUnary)) encInstance := by
        fun_prop
      have hlv' : ComputableInPolyTime (fun y : (Instance × ℕ) × (Door × ℕ) => y.1.2)
          (encPair (encPair encInstance encNat) (encPair encDoor encUnary)) encNat := by fun_prop
      have hd' : ComputableInPolyTime (fun y : (Instance × ℕ) × (Door × ℕ) => y.2.1)
          (encPair (encPair encInstance encNat) (encPair encDoor encUnary)) encDoor := by fun_prop
      have hz := encDoor_zero_polyTime hd'
      have ho := encDoor_one_polyTime hd'
      have h0 : ComputableInPolyTime
          (fun y : (Instance × ℕ) × (Door × ℕ) =>
            if y.1.2 == y.2.1.zero.source then some ((scdLocs y.1.1).idxOf y.2.1.zero.target)
            else none)
          (encPair (encPair encInstance encNat) (encPair encDoor encUnary))
          (encOption encUnary) := by
        have hcond := hlv'.decide_eq' (encTunnel_source_polyTime hz)
        have hidx := ComputableInPolyTime.idxOfWithInput (hlocs.comp hI')
          (encTunnel_target_polyTime hz)
        exact (hcond.ite ((ComputableInPolyTime.optionSome encUnary).comp hidx)
          (.const none)).of_enc_eq fun y => by simp [beq_iff_eq]
      have h1 : ComputableInPolyTime
          (fun y : (Instance × ℕ) × (Door × ℕ) =>
            if y.1.2 == y.2.1.one.source then some ((scdLocs y.1.1).idxOf y.2.1.one.target)
            else none)
          (encPair (encPair encInstance encNat) (encPair encDoor encUnary))
          (encOption encUnary) := by
        have hcond := hlv'.decide_eq' (encTunnel_source_polyTime ho)
        have hidx := ComputableInPolyTime.idxOfWithInput (hlocs.comp hI')
          (encTunnel_target_polyTime ho)
        exact (hcond.ite ((ComputableInPolyTime.optionSome encUnary).comp hidx)
          (.const none)).of_enc_eq fun y => by simp [beq_iff_eq]
      exact ComputableInPolyTime.cons' h0 (ComputableInPolyTime.cons' h1 (.const []))
    exact ComputableInPolyTime.cons' (.const (some 0))
      (ComputableInPolyTime.cons' hacc hmoves)
  have hdoorRows : ComputableInPolyTime
      (fun I : Instance =>
        I.doors.zipIdx.flatMap fun pj =>
          [ scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial false I.doors.zipIdx,
            scdDoorRow (scdLocs I).length I.doors.length pj.2 pj.1.initial true I.doors.zipIdx ])
      encInstance (encList (encList (encOption encUnary))) := by
    apply ComputableInPolyTime.flatMapWithInput hzip
    exact ComputableInPolyTime.cons' (scdDoorRow_polyTime false)
      (ComputableInPolyTime.cons' (scdDoorRow_polyTime true) (.const []))
  have hsinkRow : ComputableInPolyTime
      (fun I : Instance =>
        [List.replicate (2 * I.doors.length + 2)
          (some ((scdLocs I).length + 2 * I.doors.length))])
      encInstance (encList (encList (encOption encUnary))) :=
    ComputableInPolyTime.cons'
      (ComputableInPolyTime.replicate (.unary_add' (.unary_mul' (.const 2) hd) (.const 2))
        ((ComputableInPolyTime.optionSome encUnary).comp hsink))
      (.const [])
  exact ComputableInPolyTime.listAppend'
    (ComputableInPolyTime.listAppend' hlocRows hdoorRows) hsinkRow

private theorem reduceSCD_polyTime :
    ComputableInPolyTime reduceSCD encInstance encBinaryPFA := by
  let encRow := encPair (encOption encNat) (encOption encNat)
  have htable : ComputableInPolyTime (fun I : Instance => (reduceSCD I).table)
      encInstance (encList encRow) := by
    have hM : ComputableInPolyTime scdNumLetters encInstance encUnary :=
      .unary_add' (.unary_mul' (.const 2)
        ((ComputableInPolyTime.length_list encDoor).comp (by fun_prop))) (.const 2)
    have hzipRows : ComputableInPolyTime (fun I : Instance => (scdRows I).zipIdx)
        encInstance (encList (encPair (encList (encOption encUnary)) encUnary)) :=
      (ComputableInPolyTime.zipIdx (encList (encOption encUnary))).comp scdRows_polyTime
    simp only [reduceSCD_table_eq]
    apply ComputableInPolyTime.flatMapWithInput hzipRows
    have hI : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) => x.1)
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary)) encInstance := by
      fun_prop
    have hrow : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) => x.2.1)
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
        (encList (encOption encUnary)) := by fun_prop
    have hq : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) => x.2.2)
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary)) encUnary := by
      fun_prop
    have hM1 : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) => scdNumLetters x.1 + 1)
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary)) encUnary :=
      .unary_add' (hM.comp hI) (.const 1)
    have hbase : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) => x.2.2 * (scdNumLetters x.1 + 1))
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary)) encUnary :=
      .unary_mul' hq hM1
    have hpref : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) =>
          x.2.1.zipIdx.map fun pc =>
            (some (x.2.2 * (scdNumLetters x.1 + 1) + (pc.2 + 1)),
              pc.1.map fun q' => q' * (scdNumLetters x.1 + 1)))
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
        (encList encRow) := by
      apply ComputableInPolyTime.mapWithInput
        ((ComputableInPolyTime.zipIdx (encOption encUnary)).comp hrow)
      have hx : ComputableInPolyTime
          (fun y : (Instance × (List (Option ℕ) × ℕ)) × (Option ℕ × ℕ) => y.1)
          (encPair (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
            (encPair (encOption encUnary) encUnary))
          (encPair encInstance (encPair (encList (encOption encUnary)) encUnary)) := by fun_prop
      have hopt : ComputableInPolyTime
          (fun y : (Instance × (List (Option ℕ) × ℕ)) × (Option ℕ × ℕ) => y.2.1)
          (encPair (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
            (encPair (encOption encUnary) encUnary)) (encOption encUnary) := by fun_prop
      have hc : ComputableInPolyTime
          (fun y : (Instance × (List (Option ℕ) × ℕ)) × (Option ℕ × ℕ) => y.2.2)
          (encPair (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
            (encPair (encOption encUnary) encUnary)) encUnary := by fun_prop
      have hfst : ComputableInPolyTime
          (fun y : (Instance × (List (Option ℕ) × ℕ)) × (Option ℕ × ℕ) =>
            some (y.1.2.2 * (scdNumLetters y.1.1 + 1) + (y.2.2 + 1)))
          (encPair (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
            (encPair (encOption encUnary) encUnary)) (encOption encNat) :=
        (ComputableInPolyTime.optionSome encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp
            (.unary_add' (hbase.comp hx) (.unary_add' hc (.const 1))))
      have hsnd : ComputableInPolyTime
          (fun y : (Instance × (List (Option ℕ) × ℕ)) × (Option ℕ × ℕ) =>
            y.2.1.map fun q' => q' * (scdNumLetters y.1.1 + 1))
          (encPair (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
            (encPair (encOption encUnary) encUnary)) (encOption encNat) := by
        apply ComputableInPolyTime.optionMapWithInput hopt
        exact ComputableInPolyTime.unary_to_binary.comp
          (.unary_mul' (by fun_prop) (hM1.comp (hx.comp (.fst _ _))))
      exact hfst.prod hsnd
    have hlast : ComputableInPolyTime
        (fun x : Instance × (List (Option ℕ) × ℕ) =>
          [(some (x.2.2 * (scdNumLetters x.1 + 1) + scdNumLetters x.1),
            some (x.2.2 * (scdNumLetters x.1 + 1)))])
        (encPair encInstance (encPair (encList (encOption encUnary)) encUnary))
        (encList encRow) :=
      ComputableInPolyTime.cons'
        (((ComputableInPolyTime.optionSome encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp (.unary_add' hbase (hM.comp hI)))).prod
         ((ComputableInPolyTime.optionSome encNat).comp
          (ComputableInPolyTime.unary_to_binary.comp hbase)))
        (.const [])
    exact ComputableInPolyTime.listAppend' hpref hlast
  exact (ComputableInPolyTime.of_eq (f := BinaryPFA.mk) fun _ => rfl).comp htable

/-- Checking whether a binary PFA is carefully synchronizing is `PSPACE`-hard. -/
theorem binaryCarefulSync_pspaceHard : PSPACEHard encBinaryPFA BinaryCarefulSync :=
  Reachability_pspaceComplete.2.trans ⟨reduceSCD, reduceSCD_polyTime, reduceSCD_correct⟩

/-- **Theorem (Vorel 2016, `main.tex:146-148`)**: Given a partial finite automaton
`A = (Q, Σ, δ)`, checking whether `A` is carefully synchronizing is `PSPACE`-complete even for
a binary alphabet `|Σ| = 2`. -/
theorem vorel_pspaceComplete : PSPACEComplete encBinaryPFA BinaryCarefulSync :=
  ⟨binaryCarefulSync_mem_PSPACE, binaryCarefulSync_pspaceHard⟩

end Papers.arxiv_2302_01225
