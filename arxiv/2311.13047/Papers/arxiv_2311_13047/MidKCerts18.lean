module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "On the
   Largest Prime factor of the k-generalized Lucas numbers", arXiv:2311.13047,
   https://arxiv.org/abs/2311.13047. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13047.Defs
import Mathlib.Tactic
import Papers.arxiv_2311_13047.SmallKBatch
import Papers.arxiv_2311_13047.SmallKCore

/-!
# Certified 5D LLL Bounds ($n \le 620$) for $569 \le k \le 592$

Verifies 5-dimensional inhomogeneous LLL certificates for $569 \le k \le 592$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_569_592 : List FiveDCert := [
  { k := 569, b := 730, Q := 748, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000000003,
    w0 :=
      (((0x6ef2661c629ec902f8 * radix256 +
           0xeaee7a3bf8195cf38c192bf788db310e7feca16a02f74330b024b014d4ed0e46) * radix256 +
         0x6ba3474b76925e7f92dfbc9553efc0f67de33dfc81c13e7a95c29cf3118ac325) : ℤ),
    w1 :=
      (((0xafd8bcb53ccb6cf4bd * radix256 +
           0xfa39edf89581a962288b0bd725008858ebeec94223c939aa9de8c9e3780d4238) * radix256 +
         0x51eb198dad7e7439845d783bd92719d90ad2cf66bc5a1acb99f4ecf33ed99f4d) : ℤ),
    w2 :=
      (((0x1019c53f13f718f6156 * radix256 +
           0xa8bea815f834cbcd145b3f0bf7a2aaf2a86987cda09d20af052d37ba7274d66b) * radix256 +
         0x18f1486d2cfc573d8d0535bb50c8faf9989dd1a08d1e0e644931fc2f4f7b3fad) : ℤ),
    w3 :=
      (((0x137779d40a5b9c3a3ae * radix256 +
           0x8c478ae4c3cde9f406645adcbc792dc45dabf377370f5157afaff7b2fb65fea6) * radix256 +
         0x8791c36401e1c587ac3afca409f89edc41e0f16339c5ee3225a38b86bea9b9da) : ℤ),
    w4 :=
      (((0x6ef2661c629ec902f8 * radix256 +
           0xeaee7a3bf8195cf38c192bf788db310e7feca16a02f74330b024b014d4ed0e46) * radix256 +
         0x6ba3474b76925e7f92dfbc9553efc0f67de33dfc81c13e7a95c29cf3118a9b21) : ℤ),
    q :=
      -(((0x40e65698da2ca3f1c5 * radix256 +
            0xf4b73bc9d684c6e9c71dfdf9c25574a6c0227d820d1f679edc419cea32033f1) * radix256 +
          0xe647d24236ec15b9f17dbba6853758e28cef916a3a98dc51043250002da76fad) : ℤ),
    nUb := (0x31a9b5339c1689add7dd2fdbf97aeb1d9ab9 : ℤ) },
  { k := 570, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000000003,
    w0 :=
      (((0xd8f47f4dff86abc30 * radix256 +
           0x9d76694dcd40f9c46696d292ebd6971a0bfcb96cf6cf6d73a1d00a1bee4029fa) * radix256 +
         0x5c2fc3196c0c839deca719c1b76995428b23cd215019b5fe42ed9f0813553377) : ℤ),
    w1 :=
      (((0x157dd9affd88b7f320 * radix256 +
           0xea33dccf365bb7a3566c5d43ececebfa10acc5b4ec72b52f1a9ea337e4748bf1) * radix256 +
         0x47ffb7fa3a697e9f8563dbb38092c74259c428738f6e056eb6b26745e53effc) : ℤ),
    w2 :=
      (((0x1f7c10a82171a3ddd0 * radix256 +
           0x83948d7eefc0e13ad9e75ff29aa64e1ae61456b95ee994fab77d5331cf800b08) * radix256 +
         0xd49da5eb10f87bb0d7469fd2e01736f7ddbe8e63ac5e15273126891eca36de37) : ℤ),
    w3 :=
      (((0x26111e36fb9074c63c * radix256 +
           0x37bac6345981535f32dc9833da467a40294ede86b452d5ea9ba57f1545607eba) * radix256 +
         0x684b3f19f4f65604d578ffb501888b7028243f1eba08730117216c5d228e92a6) : ℤ),
    w4 :=
      (((0xd8f47f4dff86abc30 * radix256 +
           0x9d76694dcd40f9c46696d292ebd6971a0bfcb96cf6cf6d73a1d00a1bee4029fa) * radix256 +
         0x5c2fc3196c0c839deca719c1b76995428b23cd215019b5fe42ed9f0813553105) : ℤ),
    q :=
      -(((0x7ee91bb1d904d36f0 * radix256 +
            0x4cbd7381691abddeefd58ab1011654e004b00c47f5a347bb78ce991bf63461f6) * radix256 +
          0xa8503866379a144c0baf23f9809f97319a787565e8dd2a58a87d876c4b0428a4) : ℤ),
    nUb := (0x3246f14a15f2b8317c2858fdfebbf4715ce0 : ℤ) },
  { k := 571, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000000003,
    w0 :=
      (((0x115f3b78b2fa5fd961 * radix256 +
           0x73dac511e2f946884bd0c279395fc662e16b851752450b55c46c593b37d299a5) * radix256 +
         0x5579dcf0d73692ed3b695deb7eb1260deaffda0e1a5b3ea07a8e4067b5821ebb) : ℤ),
    w1 :=
      (((0x1b88b24a2901c3972d * radix256 +
           0x70c06622d322e58aebdbcaae9cc64363aec843a7078287297e302cc9ea50e5b7) * radix256 +
         0xc121e72c8b4109b1096cff323e9a23ac5da7eaebaceabb8a0958c4aeed6cc51) : ℤ),
    w2 :=
      (((0x285627555b1a2d8a97 * radix256 +
           0xd0a69978182b73fa6d0bc8c808e053d01ee637dd771d72053108c4adbe396be0) * radix256 +
         0x65ce9ca768a359106691082f0bd6c814eb796e434a951280318abcb15dda7ba0) : ℤ),
    w3 :=
      (((0x30c4f5a2dcdf82cb42 * radix256 +
           0x83ec03a7ab1aa4e1d604835a6900a6710591948b6a546cf17703ea41a9986600) * radix256 +
         0x95d233f8915ce61a1b994f07443621a455c8045cea5a717904192ae8df9eccdf) : ℤ),
    w4 :=
      (((0x115f3b78b2fa5fd961 * radix256 +
           0x73dac511e2f946884bd0c279395fc662e16b851752450b55c46c593b37d299a5) * radix256 +
         0x5579dcf0d73692ed3b695deb7eb1260deaffda0e1a5b3ea07a8e4067b5821d2a) : ℤ),
    q :=
      -(((0xa2976d1760763bdcb * radix256 +
            0xfce5a110f0299f02a00b083563667d00cd5cbe8fb53d7bd3b9c3d38eb27e4c11) * radix256 +
          0xb6984181f17d7dadd52d7207a5387c2cdadaa4a0a0736d1826074be339582859) : ℤ),
    nUb := (0x32e5d7522146957e3013d825c31bf704a145 : ℤ) },
  { k := 572, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x100000000000000000000000000000000000000000003,
    w0 :=
      -(((0x54e9187815e5c7b8b4 * radix256 +
            0x1b75703de3c30adc94679e9a4f02f82f83857b89970ff3dd5049e3ca1a9302d3) * radix256 +
          0x366c7364c80afbbb2cd31fc35917688c9e6f91d3b4a958960d7f1fa930fc2389) : ℤ),
    w1 :=
      -(((0x86947b3b3c9f491745 * radix256 +
            0x863a212f00f72cf774b1f7f5874b914e3314fcb59cc3d19632ca02739df8f73b) * radix256 +
          0x14140a92ad6e27c59e729afdbf791e43b5e7a598da273a307630f7dbe0b1c737) : ℤ),
    w2 :=
      -(((0xc527f91232c111ab28 * radix256 +
            0x6ec07f0a842e67651313ecaf85878c08887170fe10898ff75f7d345d431ccb6d) * radix256 +
          0x8d5e9649063b220dff3ae0f3dae13558388f47b0186df17684491692fe701681) : ℤ),
    w3 :=
      -(((0xee5fbe05b183ac9e74 * radix256 +
            0xfe1a2a1fbc56d1a377bf39bf88f245fecc08bb7bcea72b64ae3a871888896893) * radix256 +
          0x48b3d7086df78ee0419f6dab3e66aeb7d8684cedde5d5979f0d0d2ddb587696) : ℤ),
    w4 :=
      -(((0x54e9187815e5c7b8b4 * radix256 +
            0x1b75703de3c30adc94679e9a4f02f82f83857b89970ff3dd5049e3ca1a9302d3) * radix256 +
          0x366c7364c80afbbb2cd31fc35917688c9e6f91d3b4a958960d7f1fa930fc1fb5) : ℤ),
    q :=
      (((0x31ab62c326b9815e91 * radix256 +
           0x6ac4b0f11d34221ae04a595b3848991eaf8f812c05b3ddb8e2801ea98365f467) * radix256 +
         0xdda7972de5632c0a719f7b3a6661b5b7177813c5257de19a68b1d832afbe286f) : ℤ),
    nUb := (0x33866b0b9b86c0d6a64bc5e8b28f02e05000 : ℤ) },
  { k := 573, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x80000000000000000000000000000000000000000003,
    w0 :=
      (((0x4c3f064c7c272647d0 * radix256 +
           0xbfd72b51b265ff4de886d3b64e8a85b36889dac07d6dafdfb4db70ba980b9105) * radix256 +
         0x56af7c6ef0ba2be4022fe0dcdcf03630a9fbbfb901ecb151ffc9e2c705efa2a8) : ℤ),
    w1 :=
      (((0x78d8ec0b6574e8d0fa * radix256 +
           0x82faba883f8f9617acb4aec2865cdda7290373d01d40f0ab45db67cdae3591f4) * radix256 +
         0xe24f1a0a7611ebecc91e8db2c9b4c4e926d6fa79b2c3054df3028f0f7160bb72) : ℤ),
    w2 :=
      (((0xb109c588812ac17f92 * radix256 +
           0x568ef77285376f77ed8631b1c4cc0ee875f920bf7937144ead5f5add1fe2c50) * radix256 +
         0x679a80cc481d45eed801945b70d037cbc3fa2c02ee52e708f0eaeda80b3f68f5) : ℤ),
    w3 :=
      (((0xd60cd46d9a2d18647d * radix256 +
           0xf3d8cd025ffa5e34bf1e9bfcbe6c04aa3ff7180bd093726323c900bfbf453880) * radix256 +
         0x1756eb759d3a126e77924018a20a589f0ef41c976c602e761c8fb9bdd7a60031) : ℤ),
    w4 :=
      (((0x4c3f064c7c272647d0 * radix256 +
           0xbfd72b51b265ff4de886d3b64e8a85b36889dac07d6dafdfb4db70ba980b9105) * radix256 +
         0x56af7c6ef0ba2be4022fe0dcdcf03630a9fbbfb901ecb151ffc9e2c705efa0f0) : ℤ),
    q :=
      -(((0x2c99e5bee94dc28929 * radix256 +
            0xc3238f368d2996c9c42ddb0c37d257f3c079990f9fd340cb90fff713162a00ef) * radix256 +
          0x8b9f9d9b8557c008c6eeacd5ecc48eb87cdb3ac0b0d653fbf338ac486b74ed9f) : ℤ),
    nUb := (0x3428b03d2190938fb4b2d949b14722eb6d22 : ℤ) },
  { k := 574, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x40000000000000000000000000000000000000000003,
    w0 :=
      (((0x29ef76aa1115884119 * radix256 +
           0x364ff16ceeeb4c6ad97d66485337f870fedd2750501b7f33e6e5f492c1a7f36c) * radix256 +
         0xc6ae7d48a41db62d9119508b69acae15f47f9c08351e3b469d5876b5b39f5924) : ℤ),
    w1 :=
      (((0x42774e9fde33800c89 * radix256 +
           0xc809e697bc8ef8f36bc9d8a6b7540fcd0564d38743bb5f66ceba9af868d18248) * radix256 +
         0xb1b4d54a8a26997c22016c710fefa7931ce2d6e082c338154deb5efff7805e9c) : ℤ),
    w2 :=
      (((0x615ef9717a3dea6c90 * radix256 +
           0x4fc683b4bc944e3b5290b7791ac751e4fc3c505c413293a3a9c9055716bc1eed) * radix256 +
         0x65d94bc98ab2c3fc08c0ee30e3179604dfc9009a178202457eb1fbe5e8cfe37d) : ℤ),
    w3 :=
      (((0x75ba41a2ae659a3745 * radix256 +
           0x461da3f48196809d02b75c4fbf93d857eb18c588d938f3eedd622f42ad16886f) * radix256 +
         0x878b1bf818839798ff74f8dd08759267284f9bf1037d1492f3277510e475ec4a) : ℤ),
    w4 :=
      (((0x29ef76aa1115884119 * radix256 +
           0x364ff16ceeeb4c6ad97d66485337f870fedd2750501b7f33e6e5f492c1a7f36c) * radix256 +
         0xc6ae7d48a41db62d9119508b69acae15f47f9c08351e3b469d5876b5b39f58ab) : ℤ),
    q :=
      -(((0x1887d7f5cd1df7cb70 * radix256 +
            0x91b9f52acda3ac88924c725e641c175c0687ac36f39fe032e7d4a665a7298edb) * radix256 +
          0xeb065801e608e34e90e81be5a642f97d28633ad84da4fcceb092e84a43e213ac) : ℤ),
    nUb := (0x34ccaab418c1937a612069646c3735e40aa0 : ℤ) },
  { k := 575, b := 730, Q := 748, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x20000000000000000000000000000000000000000003,
    w0 :=
      (((0x1e7f9c1e980fa8e986 * radix256 +
           0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
         0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e40) : ℤ),
    w1 :=
      (((0x3056c4d15bc85d2064 * radix256 +
           0x34644a9ce6396f3cab7b68b11f2f767085832256be75bf4a138f43433f87b5e6) * radix256 +
         0x290821ccc6ddd9bf8edc8f09cde4a78f69b5e771ae2801d6efecca38e95d8081) : ℤ),
    w2 :=
      (((0x46d0b569cd444d663a * radix256 +
           0x68905fc9435495fc992342cc934b69545251608b9e2d0096c7817edacc88ac8b) * radix256 +
         0x70903e4665bfa4933ff63dce61f910a9d6764b893899e76a71d4be2f8ecbe80f) : ℤ),
    w3 :=
      (((0x559ebb5f0a78702832 * radix256 +
           0x6189eb9a8cca8c15193f5486701e0021789b9c7e4158e76d6b086650adf6c8ca) * radix256 +
         0x6244da9ee84feac031fcf7e956e73003b900bb6838911b6b3c708621361fd9ae) : ℤ),
    w4 :=
      (((0x1e7f9c1e980fa8e986 * radix256 +
           0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
         0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e14) : ℤ),
    q :=
      -(((0x11d728b2c3b8b436dd * radix256 +
            0x81416c7c3877091d81abeb2971661876f1453a90ec992c806836163ab2b687f8) * radix256 +
          0x92513c7de56b73586c8842e221e8b0401415d0adab9b146dc51bff87393a84ae) : ℤ),
    nUb := (0x35725e44b8170c4200b03d6dce3a4a44a6be : ℤ) },
  { k := 576, b := 730, Q := 748, N := 1,
    uLo := 0xffffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x10000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1e7f9c1e980fa8e986 * radix256 +
            0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
          0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e40) : ℤ),
    w1 :=
      -(((0x3056c4d15bc85d2064 * radix256 +
            0x34644a9ce6396f3cab7b68b11f2f767085832256be75bf4a138f43433f87b5e6) * radix256 +
          0x290821ccc6ddd9bf8edc8f09cde4a78f69b5e771ae2801d6efecca38e95d8081) : ℤ),
    w2 :=
      -(((0x46d0b569cd444d663a * radix256 +
            0x68905fc9435495fc992342cc934b69545251608b9e2d0096c7817edacc88ac8b) * radix256 +
          0x70903e4665bfa4933ff63dce61f910a9d6764b893899e76a71d4be2f8ecbe80f) : ℤ),
    w3 :=
      -(((0x559ebb5f0a78702832 * radix256 +
            0x6189eb9a8cca8c15193f5486701e0021789b9c7e4158e76d6b086650adf6c8ca) * radix256 +
          0x6244da9ee84feac031fcf7e956e73003b900bb6838911b6b3c708621361fd9ae) : ℤ),
    w4 :=
      -(((0x1e7f9c1e980fa8e986 * radix256 +
            0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
          0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e2a) : ℤ),
    q :=
      (((0x11d728b2c3b8b436dd * radix256 +
           0x81416c7c3877091d81abeb2971661876f1453a90ec992c806836163ab2b687f8) * radix256 +
         0x92513c7de56b73586c8842e221e8b0401415d0adab9b146dc51bff87393a538e) : ℤ),
    nUb := (0x3619ceca1155d3646f0b5c2e730000000000 : ℤ) },
  { k := 577, b := 730, Q := 748, N := 1,
    uLo := 0x7fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x8000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1e7f9c1e980fa8e986 * radix256 +
            0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
          0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e40) : ℤ),
    w1 :=
      -(((0x3056c4d15bc85d2064 * radix256 +
            0x34644a9ce6396f3cab7b68b11f2f767085832256be75bf4a138f43433f87b5e6) * radix256 +
          0x290821ccc6ddd9bf8edc8f09cde4a78f69b5e771ae2801d6efecca38e95d8081) : ℤ),
    w2 :=
      -(((0x46d0b569cd444d663a * radix256 +
            0x68905fc9435495fc992342cc934b69545251608b9e2d0096c7817edacc88ac8b) * radix256 +
          0x70903e4665bfa4933ff63dce61f910a9d6764b893899e76a71d4be2f8ecbe80f) : ℤ),
    w3 :=
      -(((0x559ebb5f0a78702832 * radix256 +
            0x6189eb9a8cca8c15193f5486701e0021789b9c7e4158e76d6b086650adf6c8ca) * radix256 +
          0x6244da9ee84feac031fcf7e956e73003b900bb6838911b6b3c708621361fd9ae) : ℤ),
    w4 :=
      -(((0x1e7f9c1e980fa8e986 * radix256 +
            0xb322de20adc2661f29cf7d87adc95df9943de7c5d1dc92c9ab592d088cd12ded) * radix256 +
          0x96b6e54ee172666722544c27abfbf74f55a016c4028ced692ad0cab1b0235e35) : ℤ),
    q :=
      (((0x11d728b2c3b8b436dd * radix256 +
           0x81416c7c3877091d81abeb2971661876f1453a90ec992c806836163ab2b687f8) * radix256 +
         0x92513c7de56b73586c8842e221e8b0401415d0adab9b146dc51bff87393a3af2) : ℤ),
    nUb := (0x36c300261a3a3a6a63110c1bf0de72fd67e3 : ℤ) },
  { k := 578, b := 730, Q := 748, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000003,
    w0 :=
      (((0x26d0f53e35e5629d94 * radix256 +
           0x29cf4940dd25f6563535d8dfae39492de39edd240d8b8c93f92cf2d8a1686b35) * radix256 +
         0xa215040991355bb0c66809e2112c4c8eb651e805459ec42a1c75ba1df3f888db) : ℤ),
    w1 :=
      (((0x3d85b4ad5d8aa511f3 * radix256 +
           0xe596ea99250347c1946d4a02221738e1da495d2d8d20c78220064f44922decc2) * radix256 +
         0x5c4696d77ad0ca8bda83e68d92cd58e81c9f5f94d78f2b4f42f1c0870f3513fb) : ℤ),
    w2 :=
      (((0x5a20e6e3bf6e33f678 * radix256 +
           0xe22c1cd19b82ed7008b6b5c013beda2923761a44f8a131c1db798ea3e51c506c) * radix256 +
         0x9a852842093ffd7588d794e844fb27d12c05e9c7104afe73ee127a2387bb7583) : ℤ),
    w3 :=
      (((0x6cf89161b03c31a785 * radix256 +
           0xf080fd5056190f60abc2c8daaf927421717c869045da8e286e71ebdf249a724b) * radix256 +
         0x6bc71fd2789d3a7765ca807c713d9bd298310bea1a76ecec1e42e39ec5d71fa) : ℤ),
    w4 :=
      (((0x26d0f53e35e5629d94 * radix256 +
           0x29cf4940dd25f6563535d8dfae39492de39edd240d8b8c93f92cf2d8a1686b35) * radix256 +
         0xa215040991355bb0c66809e2112c4c8eb651e805459ec42a1c75ba1df3f888d4) : ℤ),
    q :=
      -(((0x16b4bf6f27a542745f * radix256 +
            0xbbc7a15847dd516b5f37712273ddefb3f6aa80097f953aee26d95c6bf0c5818c) * radix256 +
          0xba3192cde99b6edb141bdcab81a10c59664d778f91f06725267c06691b3c9ade) : ℤ),
    nUb := (0x376df641b5b03305e6473535d2aa313f9d60 : ℤ) },
  { k := 579, b := 730, Q := 748, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000003,
    w0 :=
      -(((0x162e42fefa39ef3579 * radix256 +
            0x3c7673007e5ed5e81e69222fad5972c544dcf267962d98ff5d8567387839f0a5) * radix256 +
          0x8b58c69431af711d7e408e6d46cba20ff4ee4582bf7b16a8392bdb456c4e33a5) : ℤ),
    w1 :=
      -(((0x2327d4f55a06152ed4 * radix256 +
            0x8331aaa0a76f96b7c28987601c47b3ff30bce77fefcab71207183741ece17f09) * radix256 +
          0xf5c9acc212eae8f34335378608fbf636b6cc6f4e84c0d85e9ce7d3eac385ed07) : ℤ),
    w2 :=
      -(((0x338083efdb1a66d5fb * radix256 +
            0xeef4a2c0eb263e89298fcfd912d7f87f812ca6d243b8cf6bb3896f11b3f508aa) * radix256 +
          0x469b544ac23f4bb0f714e6b47ef6f98280e6ad4b60e8d060f597023b95dc5a9b) : ℤ),
    w3 :=
      -(((0x3e44e55c64b4aea8de * radix256 +
            0xd292d9e4c37c08c986bbe03230a98c217fbab26c3cd740b2679ee0c237531f49) * radix256 +
          0xbdcd4340a91601d8ed9d47cae6ba864a487e6611cf7ac807b6fcde087fe24162) : ℤ),
    w4 :=
      -(((0x162e42fefa39ef3579 * radix256 +
            0x3c7673007e5ed5e81e69222fad5972c544dcf267962d98ff5d8567387839f0a5) * radix256 +
          0x8b58c69431af711d7e408e6d46cba20ff4ee4582bf7b16a8392bdb456c4e33a3) : ℤ),
    q :=
      (((0xcf991f65fcc25f95b * radix256 +
           0x46bb37a02910c0cfa42065306eee4139ebdff518599d1e12a992d00974a78e64) * radix256 +
         0x6a70e62de13b77d5c4f4a918c2305426c1de29cbc545c1b663bbf8a55737bde3) : ℤ),
    nUb := (0x381ab50cbd13a8bcf47955cb1ab4bfa0387f : ℤ) },
  { k := 580, b := 730, Q := 748, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000003,
    w0 :=
      (((0x162e42fefa39ef3579 * radix256 +
           0x3c7673007e5ed5e81e69222fad5972c544dcf267962d98ff5d8567387839f0a5) * radix256 +
         0x8b58c69431af711d7e408e6d46cba20ff4ee4582bf7b16a8392bdb456c4e33a5) : ℤ),
    w1 :=
      (((0x2327d4f55a06152ed4 * radix256 +
           0x8331aaa0a76f96b7c28987601c47b3ff30bce77fefcab71207183741ece17f09) * radix256 +
         0xf5c9acc212eae8f34335378608fbf636b6cc6f4e84c0d85e9ce7d3eac385ed07) : ℤ),
    w2 :=
      (((0x338083efdb1a66d5fb * radix256 +
           0xeef4a2c0eb263e89298fcfd912d7f87f812ca6d243b8cf6bb3896f11b3f508aa) * radix256 +
         0x469b544ac23f4bb0f714e6b47ef6f98280e6ad4b60e8d060f597023b95dc5a9b) : ℤ),
    w3 :=
      (((0x3e44e55c64b4aea8de * radix256 +
           0xd292d9e4c37c08c986bbe03230a98c217fbab26c3cd740b2679ee0c237531f49) * radix256 +
         0xbdcd4340a91601d8ed9d47cae6ba864a487e6611cf7ac807b6fcde087fe24162) : ℤ),
    w4 :=
      (((0x162e42fefa39ef3579 * radix256 +
           0x3c7673007e5ed5e81e69222fad5972c544dcf267962d98ff5d8567387839f0a5) * radix256 +
         0x8b58c69431af711d7e408e6d46cba20ff4ee4582bf7b16a8392bdb456c4e33a4) : ℤ),
    q :=
      -(((0xcf991f65fcc25f95b * radix256 +
            0x46bb37a02910c0cfa42065306eee4139ebdff518599d1e12a992d00974a78e64) * radix256 +
          0x6a70e62de13b77d5c4f4a918c2305426c1de29cbc545c1b663bbf8a55737bba4) : ℤ),
    nUb := (0x38c9407e097913c648ed3b4d28123009b000 : ℤ) },
  { k := 581, b := 730, Q := 748, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000003,
    w0 :=
      (((0x2c5c85fdf473de6af2 * radix256 +
           0x78ece600fcbdabd03ccf84b65581a6b20a9a8472a4790f4bce9fbf8af1d82507) * radix256 +
         0x544b061daf83d26b7cdd5ca6ebe6b976ae7e978f60a1cf2f0f458c645e9287a5) : ℤ),
    w1 :=
      (((0x464fa9eab40c2a5da9 * radix256 +
           0x66355414edf2d6f850eb379cc7e0f41317a557fa9013cad6676155e30c52dd3) * radix256 +
         0xa1942c1c676d0f55bdb9488c1a31c55f9916933d626f38caf6969427b89ce020) : ℤ),
    w2 :=
      (((0x670107dfb634cdabf7 * radix256 +
           0xdde94581d64c7d1253193dd8f05b3e447fc31aabf07e9bb5b56224deabf180ee) * radix256 +
         0x55dbc016b1652ccee7cd9d4dd8dd86aeccfd4f338cb8dc697d05e49126e4a2c1) : ℤ),
    w3 :=
      (((0x7c89cab8c9695d51bd * radix256 +
           0xa525b3c986f811930d7008f7d4633591c2f03025e39d8a5520efc8066cc26840) * radix256 +
         0x69b9286b55a748289eb55bfbe58e6b34419ca9f43a5696ed191acbab187738d1) : ℤ),
    w4 :=
      (((0x2c5c85fdf473de6af2 * radix256 +
           0x78ece600fcbdabd03ccf84b65581a6b20a9a8472a4790f4bce9fbf8af1d82507) * radix256 +
         0x544b061daf83d26b7cdd5ca6ebe6b976ae7e978f60a1cf2f0f458c645e9287a4) : ℤ),
    q :=
      -(((0x19f323ecbf984bf2b6 * radix256 +
            0x8d766f405221819f483f2ec376fc688f26dfd10d04882d6197d655d33eed08cc) * radix256 +
          0x4d4925feb7e93cea40dbebe52e4b0be8ea97fbae01cd699be75107c35a0a5abe) : ℤ),
    nUb := (0x39799c937cfe48be5e94b054d7464c1a025c : ℤ) },
  { k := 582, b := 730, Q := 748, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000003,
    w0 :=
      (((0x58b90bfbe8e7bcd5e4 * radix256 +
           0xf1d9cc01f97b57a079a9dfba8d70c1617123516af947dee00613deffa9f2c65a) * radix256 +
         0x3b89e5196a7e0a79d7f00bcd7220314e3d78616a442053e226fe5590956474c2) : ℤ),
    w1 :=
      (((0x8c9f53d5681854bb52 * radix256 +
           0xcc6aa829dbe5adf0a2e941ea6d562a2fb71b09941187fc569a0d9e46e953c56) * radix256 +
         0xf18e335bb0dd942895a78d471e37ce2632b5de788f165ef564e048b6be95b82f) : ℤ),
    w2 :=
      (((0xce020fbf6c699b57ef * radix256 +
           0xbbd28b03ac98fa24a64ba56e0664570ffaca629fd11384611078179ca712c13c) * radix256 +
         0xde375e61b0a356aae54723379b4a46839400bb4883f1194a9ffdd255cba2b40e) : ℤ),
    w3 :=
      (((0xf913957192d2baa37b * radix256 +
           0x4a4b67930df023261afe7e648ffb9aef465a14b73e7e055c3e94d0d1eef60ab6) * radix256 +
         0x947bc481a02b847cc05ef7356ceecf89d923a58468e13e1d8a4e690ae64fa7cf) : ℤ),
    w4 :=
      (((0x58b90bfbe8e7bcd5e4 * radix256 +
           0xf1d9cc01f97b57a079a9dfba8d70c1617123516af947dee00613deffa9f2c65a) * radix256 +
         0x3b89e5196a7e0a79d7f00bcd7220314e3d78616a442053e226fe5590956474c1) : ℤ),
    q :=
      -(((0x33e647d97f3097e56d * radix256 +
            0x1aecde80a443033e9084b4641964a1418a4e5f2e47d0a0e5638cfae4c4a275fc) * radix256 +
          0xb6044e42465f89aebdb78179ac179cd7f53d7d0e4af60b133de1f326293145b1) : ℤ),
    nUb := (0x3a2bcd520c2388daa8a350feb779d7180b20 : ℤ) },
  { k := 583, b := 735, Q := 753, N := 1,
    uLo := 0x3fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x4000000000000000000000000000000000000000003,
    w0 :=
      (((0x162e42fefa39ef35793 * radix256 +
           0xc7673007e5ed5e81e683cdfc3d7ad06a0a64bb0c8c60e699c9a9f1fe68401807) * radix256 +
         0x7bd2fe6379d3e7ceeef91cfba0c46359d72b69de11d0f5fdb99023c8539574c9) : ℤ),
    w1 :=
      (((0x2327d4f55a06152ed48 * radix256 +
           0x331aaa0a76f96b7c2881bec9c7036bc97c155250ad938e3a207589cc64bf0dbb) * radix256 +
         0x8112b6e9a6d55b8e9ef3f78b4d9e58e071106b427ef5665adbea4aa2171f400) : ℤ),
    w2 :=
      (((0x338083efdb1a66d5fbe * radix256 +
           0xef4a2c0eb263e89298dbb66cf8c9093342c57822b59f7a5e6b836d516b6cd687) * radix256 +
         0x491c508b9a6edf3096168dd9c37d32c14cfb2a8841a3a81193c44a91a31d8473) : ℤ),
    w3 :=
      (((0x3e44e55c64b4aea8ded * radix256 +
           0x292d9e4c37c08c986b95c6f7931315565c77bbc9cb10a359bee8ee487240c9df) * radix256 +
         0x65a4a817020a7f417309d7b985e798e6b1bc2ddd94aa7c8c613adcf714de800) : ℤ),
    w4 :=
      (((0x162e42fefa39ef35793 * radix256 +
           0xc7673007e5ed5e81e683cdfc3d7ad06a0a64bb0c8c60e699c9a9f1fe68401807) * radix256 +
         0x7bd2fe6379d3e7ceeef91cfba0c46359d72b69de11d0f5fdb99023c8539574c7) : ℤ),
    q :=
      -(((0xcf991f65fcc25f95b4 * radix256 +
            0x6bb37a02910c0cfa41fdf0cd89889b5f71b097442132a7a056cb97cdfc7ef5b3) * radix256 +
          0x8c3e2d0b20996de9faf6227d141582342fe59cd6161e6067f42e80e1cddc83c0) : ℤ),
    nUb := (0x3adfd6c5c72cd64108efb6c32d586a258de8 : ℤ) },
  { k := 584, b := 735, Q := 753, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000003,
    w0 :=
      (((0x162e42fefa39ef35793 * radix256 +
           0xc7673007e5ed5e81e683cdfc3d7ad06a0a64bb0c8c60e699c9a9f1fe68401807) * radix256 +
         0x7bd2fe6379d3e7ceeef91cfba0c46359d72b69de11d0f5fdb99023c8539574c9) : ℤ),
    w1 :=
      (((0x2327d4f55a06152ed48 * radix256 +
           0x331aaa0a76f96b7c2881bec9c7036bc97c155250ad938e3a207589cc64bf0dbb) * radix256 +
         0x8112b6e9a6d55b8e9ef3f78b4d9e58e071106b427ef5665adbea4aa2171f400) : ℤ),
    w2 :=
      (((0x338083efdb1a66d5fbe * radix256 +
           0xef4a2c0eb263e89298dbb66cf8c9093342c57822b59f7a5e6b836d516b6cd687) * radix256 +
         0x491c508b9a6edf3096168dd9c37d32c14cfb2a8841a3a81193c44a91a31d8473) : ℤ),
    w3 :=
      (((0x3e44e55c64b4aea8ded * radix256 +
           0x292d9e4c37c08c986b95c6f7931315565c77bbc9cb10a359bee8ee487240c9df) * radix256 +
         0x65a4a817020a7f417309d7b985e798e6b1bc2ddd94aa7c8c613adcf714de800) : ℤ),
    w4 :=
      (((0x162e42fefa39ef35793 * radix256 +
           0xc7673007e5ed5e81e683cdfc3d7ad06a0a64bb0c8c60e699c9a9f1fe68401807) * radix256 +
         0x7bd2fe6379d3e7ceeef91cfba0c46359d72b69de11d0f5fdb99023c8539574c8) : ℤ),
    q :=
      -(((0xcf991f65fcc25f95b4 * radix256 +
            0x6bb37a02910c0cfa41fdf0cd89889b5f71b097442132a7a056cb97cdfc7ef5b3) * radix256 +
          0x8c3e2d0b20996de9faf6227d141582342fe59cd6161e6067f42e80e1cddc817d) : ℤ),
    nUb := (0x3b95bd01e38b902989872cef5cb76d980000 : ℤ) },
  { k := 585, b := 735, Q := 753, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000003,
    w0 :=
      (((0x2c5c85fdf473de6af27 * radix256 +
           0x8ece600fcbdabd03cd25ef1bbfb0b06621c08581d42cb97b4c2fd11738dad63e) * radix256 +
         0xdc5a404a1a9679dacabca9781729131a71152df17289f094003cdfbefc242f91) : ℤ),
    w1 :=
      (((0x464fa9eab40c2a5da90 * radix256 +
           0x66355414edf2d6f851338ddbcf86404326119432e17a0775c5587bf01c167a6c) * radix256 +
         0x39d6ab8447b90c55f2388b3840934f1e06fb3ef8d701f23381591b30f0c4ae66) : ℤ),
    w2 :=
      (((0x670107dfb634cdabf7d * radix256 +
           0xde94581d64c7d12531fdd64c8d2cc612ea26667ac0d0573d17c9845af3c4d0d0) * radix256 +
         0xd610ab6d70d4a22f4b01649ab8d0555ddbbc6dac7ad8f0170f415000e970b09b) : ℤ),
    w3 :=
      (((0x7c89cab8c9695d51bda * radix256 +
           0x525b3c986f811930d780afd133e443b2393ac1c2fbaecc8ce2f64e6d4680953b) * radix256 +
         0x4b16ba3c21528912d440a5854f364bd771f5afcd44b0032750cf79e5449f9a2b) : ℤ),
    w4 :=
      (((0x2c5c85fdf473de6af27 * radix256 +
           0x8ece600fcbdabd03cd25ef1bbfb0b06621c08581d42cb97b4c2fd11738dad63e) * radix256 +
         0xdc5a404a1a9679dacabca9781729131a71152df17289f094003cdfbefc242f90) : ℤ),
    q :=
      -(((0x19f323ecbf984bf2b68 * radix256 +
            0xd766f405221819f4840d9ec00fd58fdd04510eb10d4d4dfa7928aad8e33ba42d) * radix256 +
          0x5d7c6b3a2d22927b277be1c0296a3c0395e611076478019f811c3b71f4a0811c) : ℤ),
    nUb := (0x3c4d8420c5505a705edb1ee3b226b26219ed : ℤ) },
  { k := 586, b := 735, Q := 753, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000003,
    w0 :=
      (((0x58b90bfbe8e7bcd5e4f * radix256 +
           0x1d9cc01f97b57a079a462b1f3cd8ad9459641ba6b708abc1ae908418047cf78f) * radix256 +
         0x781af42b533e7c523d778d958cfc790dc3976758b152654f10d59b1b690631c8) : ℤ),
    w1 :=
      (((0x8c9f53d5681854bb520 * radix256 +
           0xcc6aa829dbe5adf0a25e131b561d63f035acf976d396871a1151c649c76cbdec) * radix256 +
         0xe839712408d1fc6e8b20793c03a80c1b27d177776120f31945dae403f0bd7491) : ℤ),
    w2 :=
      (((0xce020fbf6c699b57efb * radix256 +
           0xbd28b03ac98fa24a63ee70af578fb3795bf825a67b74c89edc0d2516ca4786ed) * radix256 +
         0xa107bba4a7fa1a3b191675502fbcb5c8f633e63ac9dc0e7f99843bd37cb5f2ad) : ℤ),
    w3 :=
      (((0xf913957192d2baa37b4 * radix256 +
           0xa4b67930df023261aef15f7001a6b954d486f88070d14b5738e8a7f27080f8c4) * radix256 +
         0x2f15267b98b70bf73a433b343d0e93c2c4468b1602374035ecf43e2919f7e074) : ℤ),
    w4 :=
      (((0x58b90bfbe8e7bcd5e4f * radix256 +
           0x1d9cc01f97b57a079a462b1f3cd8ad9459641ba6b708abc1ae908418047cf78f) * radix256 +
         0x781af42b533e7c523d778d958cfc790dc3976758b152654f10d59b1b690631c7) : ℤ),
    q :=
      -(((0x33e647d97f3097e56d1 * radix256 +
            0xaecde80a443033e90817e7fc1944b65bdc48ddd01c8ddb5862c14231c2efc65d) * radix256 +
          0x701e7cf8b593801c4da8eba676ab930d643a101eafce8dca350548e887b74511) : ℤ),
    nUb := (0x3d07304408a5543e37ef713ce58b2e7839e0 : ℤ) },
  { k := 587, b := 735, Q := 753, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000003,
    w0 :=
      (((0xb17217f7d1cf79abc9e * radix256 +
           0x3b39803f2f6af40f34e55622d6c9d2fb7f2e247c27cb4aabbb72de21ab4986e2) * radix256 +
         0x65c1f421cf9efa91303f350fc41b976991a8f8131e14e78c4fd4b4f6a73095b3) : ℤ),
    w1 :=
      (((0x1193ea7aad030a976a41 * radix256 +
           0x98d55053b7cb5be1454935d3fcee0891f40b65f1e34f170c5dc5b73f2357751e) * radix256 +
         0x9ae826584a4252ae5c6d5b2a60c929c8a752ba195611d4709b9a0748d02ff570) : ℤ),
    w2 :=
      (((0x19c041f7ed8d336afdf7 * radix256 +
           0x7a516075931f4494c8ab87edcd1d470a351ae186425aab4c878418e524a27eaf) * radix256 +
         0x34c51783dab0ef7ab1d805e0a953cf77969630c4b56217b4d38df87ba0ad34c5) : ℤ),
    w3 :=
      (((0x1f2272ae325a57546f69 * radix256 +
           0x496cf261be0464c35edc9958b60f95c549c56fd00d013a53066df54c8e040e34) * radix256 +
         0x54cf252ab0e13aa2b5cdf333a218a24e7707bbbb3cfffdefed8811e1edf13230) : ℤ),
    w4 :=
      (((0xb17217f7d1cf79abc9e * radix256 +
           0x3b39803f2f6af40f34e55622d6c9d2fb7f2e247c27cb4aabbb72de21ab4986e2) * radix256 +
         0x65c1f421cf9efa91303f350fc41b976991a8f8131e14e78c4fd4b4f6a73095b2) : ℤ),
    q :=
      -(((0x67cc8fb2fe612fcada3 * radix256 +
            0x5d9bd014886067d21063dfb12624359674dd4175bb83cc60a252d91d780dee3c) * radix256 +
          0x352632367aa3581d2c2e261a9cad925f15a9c20637fcece44bc5525228ff6206) : ℤ),
    nUb := (0x3dc2c5948b50a16ce1f0f70c4ee45f19a059 : ℤ) },
  { k := 588, b := 735, Q := 753, N := 1,
    uLo := 0x1ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x200000000000000000000000000000000000000003,
    w0 :=
      (((0x162e42fefa39ef35793c * radix256 +
           0x7673007e5ed5e81e68a9701a2ecb641169025a2c8f716d2c1f7d9e57cef06052) * radix256 +
         0x56b8d33254849af2b2553f3cacd12639e64258a11f79cb182d716820d830d4d1) : ℤ),
    w1 :=
      (((0x2327d4f55a06152ed483 * radix256 +
           0x31aaa0a76f96b7c288c7fe6c680ad1c288990f5f4466fd827ab1dc269aa9afe8) * radix256 +
         0x1122d993fb65e9f1197f45a5d055b7317ac34dc08cb60e2c16258baba54cfd91) : ℤ),
    w2 :=
      (((0x338083efdb1a66d5fbee * radix256 +
           0xf4a2c0eb263e89298eb77a9e94ff61ee06c8847aa5f3efc0540b30860f56b61a) * radix256 +
         0x48b639b753f45c93d52a299a07c15032b2112d7e439b3b74159c9ce921662fab) : ℤ),
    w3 :=
      (((0x3e44e55c64b4aea8ded2 * radix256 +
           0x92d9e4c37c08c986ba8d366da05ff64cb50d98bc138afd813848cfccc69028ca) * radix256 +
         0x3675b2169ab00ca04855111b67b0d3488d6b8c23cdc5e6dedec3261d19ee3297) : ℤ),
    w4 :=
      (((0x162e42fefa39ef35793c * radix256 +
           0x7673007e5ed5e81e68a9701a2ecb641169025a2c8f716d2c1f7d9e57cef06052) * radix256 +
         0x56b8d33254849af2b2553f3cacd12639e64258a11f79cb182d716820d830d4d0) : ℤ),
    q :=
      -(((0xcf991f65fcc25f95b46 * radix256 +
            0xbb37a02910c0cfa4201e8e52393f6db11f96b532b4f590565b343dcecbb94f95) * radix256 +
          0xba6a0661a6e14efe672a0669238490f79480f51f6d3c4313e8b4238acd1c2b0a) : ℤ),
    nUb := (0x3e804842763f4a4e449b3444665cd3e89000 : ℤ) },
  { k := 589, b := 740, Q := 758, N := 1,
    uLo := 0x1fffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x2000000000000000000000000000000000000000003,
    w0 :=
      -(((0x58b90bfbe8e7bcd5e4f1 * radix256 +
            0xd9cc01f97b57a079a14316dd7d882b620f5d697c988507348fa21b642e8d7143) * radix256 +
          0xfcc825dcce2200413477592b7e04ea5fc96881fe61d9681bbdda91dca2b9bfbf) : ℤ),
    w1 :=
      -(((0x8c9f53d5681854bb520c * radix256 +
            0xc6aa829dbe5adf0a20edd954d9a998adc309e77ff076552ba9dcc4bc32d71457) * radix256 +
          0x1a8fba37f4c6fd3299871c65b93c23f199b5e127589f0aebfc8a9358221d509d) : ℤ),
    w2 :=
      -(((0xce020fbf6c699b57efbb * radix256 +
            0xd28b03ac98fa24a637a66a65bc6e55f8edcb40ed67fccb36d2b00b6cddac2114) * radix256 +
          0x9a3e27e1f45557a463b3693b6b3d629dc1bb17f5e4ff25118fea9f9cd9855a47) : ℤ),
    w3 :=
      -(((0xf913957192d2baa37b4a * radix256 +
            0x4b67930df023261ae6513002b1fd73d429169e46c74e1b6dbf809bf012b0482f) * radix256 +
          0x59ca567884b6f29f01eca26ad43582aecfc33b4955cf7d3e585106e62423d38d) : ℤ),
    w4 :=
      -(((0x58b90bfbe8e7bcd5e4f1 * radix256 +
            0xd9cc01f97b57a079a14316dd7d882b620f5d697c988507348fa21b642e8d7143) * radix256 +
          0xfcc825dcce2200413477592b7e04ea5fc96881fe61d9681bbdda91dca2b9bfbd) : ℤ),
    q :=
      (((0x33e647d97f3097e56d1a * radix256 +
           0xecde80a443033e907faac2775c216d4bb3ac7e0357f14df71a3aa9580449a313) * radix256 +
         0x1dc7945b26a4fcf1650fc33a3b373991d04d5f28f6c5a2d03eb0017b7f639573) : ℤ),
    nUb := (0x3f3fbc854718757bbcd49e7e48c665bb59f6 : ℤ) },
  { k := 590, b := 740, Q := 758, N := 1,
    uLo := 0xfffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x1000000000000000000000000000000000000000003,
    w0 :=
      (((0x58b90bfbe8e7bcd5e4f1 * radix256 +
           0xd9cc01f97b57a079a14316dd7d882b620f5d697c988507348fa21b642e8d7143) * radix256 +
         0xfcc825dcce2200413477592b7e04ea5fc96881fe61d9681bbdda91dca2b9bfbf) : ℤ),
    w1 :=
      (((0x8c9f53d5681854bb520c * radix256 +
           0xc6aa829dbe5adf0a20edd954d9a998adc309e77ff076552ba9dcc4bc32d71457) * radix256 +
         0x1a8fba37f4c6fd3299871c65b93c23f199b5e127589f0aebfc8a9358221d509d) : ℤ),
    w2 :=
      (((0xce020fbf6c699b57efbb * radix256 +
           0xd28b03ac98fa24a637a66a65bc6e55f8edcb40ed67fccb36d2b00b6cddac2114) * radix256 +
         0x9a3e27e1f45557a463b3693b6b3d629dc1bb17f5e4ff25118fea9f9cd9855a47) : ℤ),
    w3 :=
      (((0xf913957192d2baa37b4a * radix256 +
           0x4b67930df023261ae6513002b1fd73d429169e46c74e1b6dbf809bf012b0482f) * radix256 +
         0x59ca567884b6f29f01eca26ad43582aecfc33b4955cf7d3e585106e62423d38d) : ℤ),
    w4 :=
      (((0x58b90bfbe8e7bcd5e4f1 * radix256 +
           0xd9cc01f97b57a079a14316dd7d882b620f5d697c988507348fa21b642e8d7143) * radix256 +
         0xfcc825dcce2200413477592b7e04ea5fc96881fe61d9681bbdda91dca2b9bfbe) : ℤ),
    q :=
      -(((0x33e647d97f3097e56d1a * radix256 +
            0xecde80a443033e907faac2775c216d4bb3ac7e0357f14df71a3aa9580449a313) * radix256 +
          0x1dc7945b26a4fcf1650fc33a3b373991d04d5f28f6c5a2d03eb0017b7f63932a) : ℤ),
    nUb := (0x4001269bd9d8ff53dae88d3d19a29c105fa0 : ℤ) },
  { k := 591, b := 740, Q := 758, N := 1,
    uLo := 0x7ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x800000000000000000000000000000000000000003,
    w0 :=
      (((0xb17217f7d1cf79abc9e3 * radix256 +
           0xb39803f2f6af40f343ca8422f3faac15a66fc2c61adfcf9d54bca7a901f44c5d) * radix256 +
         0x72f72f22f945c1cf1101e69d5ba936e09fb38a4d90d88fe3e6839a31ae83cd04) : ℤ),
    w1 :=
      (((0x1193ea7aad030a976a419 * radix256 +
           0x8d55053b7cb5be1443ddc2be38557707b787356b7bbf60341036ccff4ae57501) * radix256 +
         0x3566cbe0cf804412e12a26b623b37cb58be9e6990453fe342f44f02a0970807b) : ℤ),
    w2 :=
      (((0x19c041f7ed8d336afdf77 * radix256 +
           0xa516075931f4494c723deb6d74d12a04a451dca2aa3b27b7e21a23ccfe1bd5bb) * radix256 +
         0x793f0469082fe6259987c6bc586cb38d4839b552fbda72edfea45863bbe8713e) : ℤ),
    w3 :=
      (((0x1f2272ae325a57546f694 * radix256 +
           0x96cf261be0464c35d030e7d725bf34017d01b707afec8b993b7f6946caf1e9da) * radix256 +
         0xf53ef999ae65ebf57d617c4a547f771669b341c6facc65240eb5811429d8d3be) : ℤ),
    w4 :=
      (((0xb17217f7d1cf79abc9e3 * radix256 +
           0xb39803f2f6af40f343ca8422f3faac15a66fc2c61adfcf9d54bca7a901f44c5d) * radix256 +
         0x72f72f22f945c1cf1101e69d5ba936e09fb38a4d90d88fe3e6839a31ae83cd03) : ℤ),
    q :=
      -(((0x67cc8fb2fe612fcada35 * radix256 +
            0xd9bd014886067d2100133e9b445acaf2111772a560df9096bb7a255648f128a3) * radix256 +
          0xc26f9cbdd63a8243d0284018c80a45d4ec365c4b737b6e5048c155f85aecb5c4) : ℤ),
    nUb := (0x40c48acc727772cc89c60ad41bd7c40f1332 : ℤ) },
  { k := 592, b := 740, Q := 758, N := 1,
    uLo := 0x3ffffffffffffffffffffffffffffffffffffffffe,
    uHi := 0x400000000000000000000000000000000000000003,
    w0 :=
      (((0x162e42fefa39ef35793c7 * radix256 +
           0x673007e5ed5e81e69236954f8bb3cccec867527fefba57c07e0a0e23e8d5f7d0) * radix256 +
         0xedb3dabec9df06dc917b52e9845a0848bc2652c5151953e6ad4d05b8e7980ef1) : ℤ),
    w1 :=
      (((0x2327d4f55a06152ed4833 * radix256 +
           0x1aaa0a76f96b7c28989513dd48b2bb2a8550349f59662ee362d7eb363633281d) * radix256 +
         0x5d16a915126d803750d1c92fe27e71108c9303e70fe1f3217846c5a4c3d6f32c) : ℤ),
    w2 :=
      (((0x338083efdb1a66d5fbeef * radix256 +
           0x4a2c0eb263e89298fd2b15b81352295df38d74ec04672163acdc42df67359591) * radix256 +
         0x6692f60928775d448db98d1e665f4979df3656ede80c20164fbedfee53bdacad) : ℤ),
    w3 :=
      (((0x3e44e55c64b4aea8ded29 * radix256 +
           0x2d9e4c37c08c986bbe3a2baf8f57e7b47a3b28f846a4356d85c61342c16df874) * radix256 +
         0xced8432bde6989f69b12c6c7e9189880cc3084d0af27ebcfd84b97fe2126c2b2) : ℤ),
    w4 :=
      (((0x162e42fefa39ef35793c7 * radix256 +
           0x673007e5ed5e81e69236954f8bb3cccec867527fefba57c07e0a0e23e8d5f7d0) * radix256 +
         0xedb3dabec9df06dc917b52e9845a0848bc2652c5151953e6ad4d05b8e7980ef0) : ℤ),
    q :=
      -(((0xcf991f65fcc25f95b46b * radix256 +
            0xb37a02910c0cfa42065e7e8dbcfeee5bbce8e21f69abd722e4cddd124d5d304c) * radix256 +
          0x6f62ce56488e795abf5676465e2468c7d06cb121fac89f3acaf9bfebdc3ee689) : ℤ),
    nUb := (0x4189ed64c690673fa4aab7145a333c000000 : ℤ) }
]

private lemma certs_569_592_ok :
    checkFiveDBatch 569 592 certs_569_592 = true := by
  decide +kernel

/-- For $569 \le k \le 592$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_569_to_592_le_620 {k n : ℕ} (hk_lo : 569 ≤ k) (hk_hi : k ≤ 592)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 569 592 certs_569_592
    certs_569_592_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
