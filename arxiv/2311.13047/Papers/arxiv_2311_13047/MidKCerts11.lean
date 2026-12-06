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
# Certified 5D LLL Bounds ($n \le 620$) for $359 \le k \le 388$

Verifies 5-dimensional inhomogeneous LLL certificates for $359 \le k \le 388$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_359_388 : List FiveDCert := [
  { k := 359, b := 705, Q := 723, N := 2,
    uLo :=
      0x1000000000000000000000000000 * radix256 +
        0x166e,
    uHi :=
      0x1000000000000000000000000000 * radix256 +
        0x1673,
    w0 :=
      -(((0x47c478faf9f1f * radix256 +
            0x9d85d726e69e68b853ca2b49fe5cd2830144e4d164e36fe86adb6af7bfd56b0e) * radix256 +
          0xa9a7c3d847d3652d652d865dcabe9b741f5bc2462564c2629eef84fd1830bc92) : ℤ),
    w1 :=
      -(((0x71bfae19ff497 * radix256 +
            0x9e378eb4d354c65ac2a96b6d13c1a1ff904e2412ee0d93e13c720cecc978e5f9) * radix256 +
          0xdd4042b317ae8164e15a2a7fc37986340ca9d1eda9b2d936e74c4a3795efa852) : ℤ),
    w2 :=
      -(((0xa6a38f6ce0fd9 * radix256 +
            0x10be1e72fcbdb6da74fdd5ae164594ce54462a8f9c211b4729c349c0fe66c914) * radix256 +
          0xb8f1ba89970f485984c109c713035cd1caebab4030cb6fc99a01f55c75d7e863) : ℤ),
    w3 :=
      -(((0xc97a0d23bf0bc * radix256 +
            0x3ca6c1a45e2c2ff75abc1c4db1026dd121c0610e954c97a1357dba48eddd36d0) * radix256 +
          0x575c436ddfb82c0b33af4664020c396be712cb72fd7e71fa9986bcfd858782e4) : ℤ),
    w4 :=
      -(((0x47c478faf9f1f * radix256 +
            0x9d85d726e69e68b853ca2b49fe5cd2830144e4d164e36fe86adb6af7bfd56b0e) * radix256 +
          0xa9a7c3d847d35eb4c72d330e7cc8d7d738ca074c6af569b993b71e91b2baf817) : ℤ),
    q :=
      (((0x29fb351f05578 * radix256 +
           0xb1b78decb65da26edf40231564cf7c8f093f41892a23f8d196a1f509a37aeb) * radix256 +
         0x33987edacfe420439df60b49ebcd735929ac8f95436f9d033f9b76db2e7d5473) : ℤ),
    nUb := (0x188a04305f8ab5e874d3e639970bcf03a22 : ℤ) },
  { k := 360, b := 705, Q := 723, N := 2,
    uLo :=
      0x800000000000000000000000000 * radix256 +
        0x59e,
    uHi :=
      0x800000000000000000000000000 * radix256 +
        0x5a3,
    w0 :=
      (((0x135632c61a60f * radix256 +
           0x82fb0c43065b540f901a648d7221086a99c7f7629d8bd6e99af5926d58cacb1f) * radix256 +
         0x60f8545225bd76ff1c98bf325557dae7723d733bc5cc00c6905cc3080307a23d) : ℤ),
    w1 :=
      (((0x1ea5e0f49eae5 * radix256 +
           0x63c8014e56e0c587a02539833d26b00ea815d38bf612188cce3a729191b3749c) * radix256 +
         0x2b6416542632fb901262b3eecb7877d9cdce4d52d2593c2579fbcba416b43cf5) : ℤ),
    w2 :=
      (((0x2ce6012ccfdf1 * radix256 +
           0x5dee0454cc270218d6a53361f506969a95ece531971b2a3bf0877db4142a1898) * radix256 +
         0x38462d9eb55f90d5f11a93dee08f911b4c76abaaa761e798273a04a358195db1) : ℤ),
    w3 :=
      (((0x3648f6b28a2fa * radix256 +
           0xf4b73c363cde3e35d62e13e6765a034fcb6fe844effd4bd193243b322aa9125c) * radix256 +
         0xc0484d4bf6de7f1c30d2d24c4ba567233db85b92ddd2fb26e2588343e4571ab2) : ℤ),
    w4 :=
      (((0x135632c61a60f * radix256 +
           0x82fb0c43065b540f901a648d7221086a99c7f7629d8bd6e99af5926d58cacb1f) * radix256 +
         0x60f8545225bd761fef957db2b8bbb45c7baaabfa07736698a6793bece8dc9a56) : ℤ),
    q :=
      -(((0xb4fae2e844d5 * radix256 +
            0xe0ccf50b50857178100ad4f5cb05a7a40e4ddc29588641a33344e02438e8a97c) * radix256 +
          0xca6bc2020076bc5f84012206eef52118daa292f152574eda052ccb79a320a520) : ℤ),
    nUb := (0x190589092d6b24baba19b3087cfecc00000 : ℤ) },
  { k := 361, b := 705, Q := 723, N := 2,
    uLo :=
      0x400000000000000000000000000 * radix256 +
        0x167,
    uHi :=
      0x400000000000000000000000000 * radix256 +
        0x16c,
    w0 :=
      (((0x653f8be6d334f * radix256 +
           0xd4aa5765c3ef1d5c87dc12a5295233bba39cbc599f093cc689bf5b612372a8f1) * radix256 +
         0x4a2f98c11137e04258cbaa181179025c92b01ae1eb030ffbac3056bd96b6e6d4) : ℤ),
    w1 :=
      (((0xa079825c7c36f * radix256 +
           0xb3b60da8bd1627730146e943f4db26538a1ccc750cf26d6b356d3a8fd394eb8d) * radix256 +
         0x19e84b3b5ef6849ceba9d2f041b0974669aaff08b525129ff75a2498db921600) : ℤ),
    w2 :=
      (((0xeb1752bd7d1a9 * radix256 +
           0xe92a6ca760b3a2734bdb8987445463ad44538b9a63f96f5d0764a6c8e18d257f) * radix256 +
         0xffaef56027971d3f8902b8b9e87ba02520f73b8b34e3269e95e0f96f19a00555) : ℤ),
    w3 :=
      (((0x11c3d5dcd9c4c4 * radix256 +
           0xf893add16849d5d61a91b890a9199dd20002e6038f88e50d59721fbb6a31f2c0) * radix256 +
         0xb7dccff12a4135f3edef670a3ba269379cf2eaed7551dac3c6e81e7fd89a4f6f) : ℤ),
    w4 :=
      (((0x653f8be6d334f * radix256 +
           0xd4aa5765c3ef1d5c87dc12a5295233bba39cbc599f093cc689bf5b612372a8f1) * radix256 +
         0x4a2f98c11137ddfa10ca73989f78586d2073f7cc9b4dbc2110107e01d5b8b3d1) : ℤ),
    q :=
      -(((0x3b39f675a901f * radix256 +
            0xdf0bb642f9270a16796ad69ecb88f297e680101b6de930a4abaddf2eb022429b) * radix256 +
          0xcfb8b27a4dc1d6f4c9e6836693d055b88de6b60276d8d39707c81f92fe55520b) : ℤ),
    nUb := (0x1983214fcfa9180f6d2035bfe87cc54c77e : ℤ) },
  { k := 362, b := 705, Q := 723, N := 2,
    uLo :=
      0x200000000000000000000000000 * radix256 +
        0x58,
    uHi :=
      0x200000000000000000000000000 * radix256 +
        0x5d,
    w0 :=
      -(((0x6836571417222 * radix256 +
            0x434fd329b94ccba69e762c14178d01f5f7ea2b349b1456a09c8fdc5d2f6df55f) * radix256 +
          0x3744efdd0a43f91c6509f37f53b3c155b62cbbb56c75bba82bbe8bad3dcb5ee5) : ℤ),
    w1 :=
      -(((0xa52c2b3137206 * radix256 +
            0x6b8bae25d6c66a2335e7dbc80899cfb6ee4e2c9582ff182d6fc4fd91ceb94e1d) * radix256 +
          0x1ebd7c62b48dd92633c9f73c9a5e0d65e43ba4fc533ac8496f9a7c40bc45dc45) : ℤ),
    w2 :=
      -(((0xf1f930014ec53 * radix256 +
            0xcf91a11ac6a830e4b4d23f1315528ce6b37c09434e7974130699be8a8c3ab09d) * radix256 +
          0x8410538c4b2b5bbf6d203b67471e5deb93617a9c1ca660d863f6af7ecbb01c41) : ℤ),
    w3 :=
      -(((0x1248f91cceeefe * radix256 +
            0xc5fe9c52351fbff6b081aeef3fd4f31880e7e0f0469ce9072bd6f9f14d58f18) * radix256 +
          0x4459f2124ada7a62db016ce051c855fad9ecf302618bc7dab277f85ad78a3201) : ℤ),
    w4 :=
      -(((0x6836571417222 * radix256 +
            0x434fd329b94ccba69e762c14178d01f5f7ea2b349b1456a09c8fdc5d2f6df55f) * radix256 +
          0x3744efdd0a43f7efb39eecfe68b214ddba25d2a2c5f5f6554d40ef26d4a94cd2) : ℤ),
    q :=
      (((0x3cf5d41d1ffe4 * radix256 +
           0x283bdafc1d799e7c9771afb3f10ccdc0f6640160e7eac18cd33521349f4b58bd) * radix256 +
         0xe7788c85aa4b867f121d7c321d599b4d43c45dd02847f20e8500d96a88ade212) : ℤ),
    nUb := (0x1a02d470510f818d04c03b557ea9f50bb00 : ℤ) },
  { k := 363, b := 710, Q := 728, N := 2,
    uLo :=
      0x2000000000000000000000000000 * radix256 +
        0x2d4,
    uHi :=
      0x2000000000000000000000000000 * radix256 +
        0x2d9,
    w0 :=
      (((0xe75bc5ba5c61f * radix256 +
           0x70af736b52ac1dd699ca255f2f2514abd029638a255c92877d717af19ec080ac) * radix256 +
         0xdf6eb437693834797b9055cb0c8ea86073e93f4fd8687417c0e0c325cf9487f4) : ℤ),
    w1 :=
      (((0x16eb1cc57d9091 * radix256 +
           0x554d07fcd97e82c48d32520c0e7b9b669b806eb5577dc22cd3849f210569fe73) * radix256 +
         0x4e1bde445c1172f034e84c529bc5bb2601197d2fd334378bc03b405bca8633b0) : ℤ),
    w2 :=
      (((0x21932a0f0d5cf8 * radix256 +
           0x12539b26281660eb1630219c3f7410689113c145602e5744f362dda7358f9ccb) * radix256 +
         0x80bebb00b4699f334ca84e22c11ef4c473c0e98d797bf45303db27ab903939a9) : ℤ),
    w3 :=
      (((0x2898160d836b09 * radix256 +
           0xc5009cb127bfe41662d99301b766834891a12112f6920c489784df8cdb66009b) * radix256 +
         0x18686a28dd5811fa3081a5b7d436c461337de71e206f1550e88604dd2a1cf64a) : ℤ),
    w4 :=
      (((0xe75bc5ba5c61f * radix256 +
           0x70af736b52ac1dd699ca255f2f2514abd029638a255c92877d717af19ec080ac) * radix256 +
         0xdf6eb4376938332bb3f3483bbe916ade2f692fee3195b887857b03f99e0591cf) : ℤ),
    q :=
      -(((0x8756069d7ca71 * radix256 +
            0xe49d949186d264edf3682cacdf5686bacb570b2b32212fa55613242f66a97dc6) * radix256 +
          0x6ead2a0cf2db14b5f346666cc4a9104cb99b3ec9025aadfd035dd2ce77b073dd) : ℤ),
    nUb := (0x1bb496f1d583d7f04dc4c84e3ce036c7d00 : ℤ) },
  { k := 364, b := 705, Q := 723, N := 2,
    uLo :=
      0x80000000000000000000000000 * radix256 +
        0x3,
    uHi :=
      0x80000000000000000000000000 * radix256 +
        0x8,
    w0 :=
      (((0x237a07d169a8 * radix256 +
           0x571e750f946aaeef8f48cdd1f256870a172af8b4118b7a65de1eeeab905212b2) * radix256 +
         0xc3a77e01618192d2498fd5e16c4aebd3dea5ee35bcc975537c561df4328d7948) : ℤ),
    w1 :=
      (((0x383aad869713 * radix256 +
           0xf2e87a1c66b5024c5fe1db22d8c5e04f2f647fff4211bfb944396fea4979e14d) * radix256 +
         0xefbb41b21b008c1ad34323f1dc57f3fccfb326c46831dc967e7c2f0e6a31afb5) : ℤ),
    w2 :=
      (((0x525fd265e797 * radix256 +
           0x7b9dad1ed4b58a16f9b0a33d1bf4d5b0dcc14b52a7bd5c1183dc43ef350fae91) * radix256 +
         0x4ff4914594e85171085510f4b15d3d1857ae4f8199f7facecf7eddc557e77fe) : ℤ),
    w3 :=
      (((0x63987baed258 * radix256 +
           0xf66d13efcfa7d0d20ad3f06dda8eb13e013b8fe99db429797ad7651ebfa6dbc4) * radix256 +
         0xdbe1746d20d321b686f6d9c8619e5925fa39e854f670db5f7f3a17091fa7f7f0) : ℤ),
    w4 :=
      (((0x237a07d169a8 * radix256 +
           0x571e750f946aaeef8f48cdd1f256870a172af8b4118b7a65de1eeeab905212b2) * radix256 +
         0xc3a77e01618192d0b01b08386a7d64f65db061681bfaf05ff9383aea8af30c80) : ℤ),
    q :=
      -(((0x14c0a5b52d6b * radix256 +
            0x9bca050cd24a535cd0990d50e66f59451839874b30864553661a813eb927ce9b) * radix256 +
          0x2c13c3b0b97efb8b0061da7f51693b17769f2464d9d63b493eb47bbe0023e4fa) : ℤ),
    nUb := (0x1c3e7f3357e0c3af521bcc6371caba92200 : ℤ) },
  { k := 365, b := 705, Q := 723, N := 2,
    uLo :=
      0x3fffffffffffffffffffffffff * radix256 +
        0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    uHi :=
      0x40000000000000000000000000 * radix256 +
        0x4,
    w0 :=
      (((0x237a07d169a8 * radix256 +
           0x571e750f946aaeef8f48cdd1f256870a172af8b4118b7a65de1eeeab905212b2) * radix256 +
         0xc3a77e01618192d2498fd5e16c4aebd3dea5ee35bcc975537c561df4328d7948) : ℤ),
    w1 :=
      (((0x383aad869713 * radix256 +
           0xf2e87a1c66b5024c5fe1db22d8c5e04f2f647fff4211bfb944396fea4979e14d) * radix256 +
         0xefbb41b21b008c1ad34323f1dc57f3fccfb326c46831dc967e7c2f0e6a31afb5) : ℤ),
    w2 :=
      (((0x525fd265e797 * radix256 +
           0x7b9dad1ed4b58a16f9b0a33d1bf4d5b0dcc14b52a7bd5c1183dc43ef350fae91) * radix256 +
         0x4ff4914594e85171085510f4b15d3d1857ae4f8199f7facecf7eddc557e77fe) : ℤ),
    w3 :=
      (((0x63987baed258 * radix256 +
           0xf66d13efcfa7d0d20ad3f06dda8eb13e013b8fe99db429797ad7651ebfa6dbc4) * radix256 +
         0xdbe1746d20d321b686f6d9c8619e5925fa39e854f670db5f7f3a17091fa7f7f0) : ℤ),
    w4 :=
      (((0x237a07d169a8 * radix256 +
           0x571e750f946aaeef8f48cdd1f256870a172af8b4118b7a65de1eeeab905212b2) * radix256 +
         0xc3a77e01618192d17cd56f0ceb6428651e2b27ceec6232d9bac72c6f5ec042e4) : ℤ),
    q :=
      -(((0x14c0a5b52d6b * radix256 +
            0x9bca050cd24a535cd0990d50e66f59451839874b30864553661a813eb927ce9b) * radix256 +
          0x2c13c3b0b97efa6a91c4fb1c61a1e50ef450f4e0930693bfe1fc37f0efb14418) : ℤ),
    nUb := (0x1ccab23745af08704289d540ec351a63f3d : ℤ) },
  { k := 366, b := 705, Q := 723, N := 2,
    uLo :=
      0x1fffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1c53a9ee57e2e * radix256 +
            0x73c4b46c1c05c727072f0cc3845abe6c416f286cbde86c2dc0bc6b753c83a41b) * radix256 +
          0x97b9c4899a60c77e310f747817299424126ff6eea99d36c8c0df24b1957087b1) : ℤ),
    w1 :=
      -(((0x2ce59d7c6d8cb * radix256 +
            0x18cf302b13b7f252d9c8f14f997dbe5c58857973037e6c1b209448055fdc6b0d) * radix256 +
          0xd23a854d2273f7d0e55247a83fa67868b04d257e374c107a82bae6337f3c107f) : ℤ),
    w2 :=
      -(((0x41c5d7867c326 * radix256 +
            0x5f05b87e54d49d2802eb002eee88681a38366e0083adc0bf5057527952d5d654) * radix256 +
          0x1f1b4ae8a40e956715ec6fe597c74e7c848e8a389120fa1d1353e56722330a27) : ℤ),
    w3 :=
      -(((0x4f85fe799397c * radix256 +
            0xb4bda8bf9a70ee402db6913514f496ff7adb4f7f782500e5ca5e25b515e1ba99) * radix256 +
          0x56b25115c191b7bf47b16cd5f3eccc8580df259e40d0edcff553e8cf5e9389bf) : ℤ),
    w4 :=
      -(((0x1c53a9ee57e2e * radix256 +
            0x73c4b46c1c05c727072f0cc3845abe6c416f286cbde86c2dc0bc6b753c83a41b) * radix256 +
          0x97b9c4899a60c779155164f74a95b24b00744c20167e064a59255f9ff7692810) : ℤ),
    q :=
      (((0x1091f38e15a9c * radix256 +
           0xa50a7bbef7b22b2bd299e48c1522fff0171651064595ffed5fd7dc902358c6f2) * radix256 +
         0x3a80c0c3881337947296d9281be60ef729b57e03e252bd431b6cb4de12450c84) : ℤ),
    nUb := (0x1d5938184ef6d7df037f3b1ba3ae81a3ab4 : ℤ) },
  { k := 367, b := 710, Q := 728, N := 2,
    uLo :=
      0x200000000000000000000000000 * radix256 +
        0x0,
    uHi :=
      0x200000000000000000000000000 * radix256 +
        0x5,
    w0 :=
      -(((0x2e66363392f69a * radix256 +
            0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
          0xf11824b135aebf29ec78cfe3294727f084790a794b5e5b6685452967f3bc978f) : ℤ),
    w1 :=
      -(((0x498a85292216c2 * radix256 +
            0x85d1b6171935d7ab30a5a902a6b354c9b53f0d976d01a9a9d606cf1ea29f6fa2) * radix256 +
          0x2ced12c98b447eb50092d674341431031ae34e99deba651ca86ef3d137b3e2f9) : ℤ),
    w2 :=
      -(((0x6bbc5a804a0f7b * radix256 +
            0x89fd216733c3faa0a3ff9deacf169f6f4a95187af6e65ecd86e542b24fed75aa) * radix256 +
          0x56e46fd2eedf171ea72c9e95d97cf76695d0771a9b236e38c7b893009ac50df6) : ℤ),
    w3 :=
      -(((0x82425b2ca3ca19 * radix256 +
            0x7bf5dc206dd8c03cca85540032d5a9fa1fc10e81920d3a9ff6068e1c444f8896) * radix256 +
          0x4a01d70dd7514c4534c0ab98d73bcf62d1d923495dbc4eb64d22f5c32c1825b2) : ℤ),
    w4 :=
      -(((0x2e66363392f69a * radix256 +
            0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
          0xf11824b135aebee6fbd5b3a84c5315a52aa36b90d7c310a9e6f6762c6e2094af) : ℤ),
    q :=
      (((0x1b244ef58f2028 * radix256 +
           0x4b3dd887f7970545e314662f21ddbdb4927c1380addcd39efec48baf926833e1) * radix256 +
         0x3bd4ee1855961ee5dc72e7bfc9246dbde3614b3febe72a64f9efc532ec3363d5) : ℤ),
    nUb := (0x1dea19080039bb5477db10d8ab16b72e46f : ℤ) },
  { k := 368, b := 705, Q := 723, N := 2,
    uLo :=
      0x7ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x5d3b2760cc8a7 * radix256 +
           0x654b8b8db21b4082782566d9cc6aa65524e449a5da8b3d0484ef76349966f616) * radix256 +
         0xaac5baf597c145e8df993669b5b754c4c9e8ec2b46cea5dfb91eb84795ba3d92) : ℤ),
    w1 :=
      (((0x93c48b36cc132 * radix256 +
           0xed389e130699d4de63bbbe8b18b683e2e4857395acb803c5e9cb0d20f15a810e) * radix256 +
         0x33144e294de8d63bfe86f255584d4c4470b6bf27d902dab3fd758443670514bd) : ℤ),
    w2 :=
      (((0xd879d0a3efdd9 * radix256 +
           0xd549d6fd050139612f4accae537a700d7945ca0e19520dcfc09e52f8b4c13281) * radix256 +
         0xdb4993f76930112794323510ec40fe4bc00057f070566308d3cd2137d84dfcc4) : ℤ),
    w3 :=
      (((0x105bb925e7d2ed * radix256 +
           0xdce46af8b8174c4c1b79e087bbfaf11c1bd9f544351fbb8e8a3ecdc3e7d004c0) * radix256 +
         0xfe9e0b06752896b9b58ff15ccbe309a78145c529e44ae022ce3f2f571e962f7d) : ℤ),
    w4 :=
      (((0x5d3b2760cc8a7 * radix256 +
           0x654b8b8db21b4082782566d9cc6aa65524e449a5da8b3d0484ef76349966f616) * radix256 +
         0xaac5baf597c145e4ab910452ff98485006c77b647322b2f1d144e95940aeedbc) : ℤ),
    q :=
      -(((0x368963d5ff88b * radix256 +
            0x87ed1285547e945beb9657b14c4bdd8dbfa129efd22cc6c164db96ec57f38af7) * radix256 +
          0x884e9333b62796541bf7f25c70ef6cf25f91e9a7962589511b1eb514a07335d8) : ℤ),
    nUb := (0x1e7d5d4ef2ae87dea072f5a199046800000 : ℤ) },
  { k := 369, b := 705, Q := 723, N := 2,
    uLo :=
      0x3ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x5d3b2760cc8a7 * radix256 +
            0x654b8b8db21b4082782566d9cc6aa65524e449a5da8b3d0484ef76349966f616) * radix256 +
          0xaac5baf597c145e8df993669b5b754c4c9e8ec2b46cea5dfb91eb84795ba3d92) : ℤ),
    w1 :=
      -(((0x93c48b36cc132 * radix256 +
            0xed389e130699d4de63bbbe8b18b683e2e4857395acb803c5e9cb0d20f15a810e) * radix256 +
          0x33144e294de8d63bfe86f255584d4c4470b6bf27d902dab3fd758443670514bd) : ℤ),
    w2 :=
      -(((0xd879d0a3efdd9 * radix256 +
            0xd549d6fd050139612f4accae537a700d7945ca0e19520dcfc09e52f8b4c13281) * radix256 +
          0xdb4993f76930112794323510ec40fe4bc00057f070566308d3cd2137d84dfcc4) : ℤ),
    w3 :=
      -(((0x105bb925e7d2ed * radix256 +
            0xdce46af8b8174c4c1b79e087bbfaf11c1bd9f544351fbb8e8a3ecdc3e7d004c0) * radix256 +
          0xfe9e0b06752896b9b58ff15ccbe309a78145c529e44ae022ce3f2f571e962f7d) : ℤ),
    w4 :=
      -(((0x5d3b2760cc8a7 * radix256 +
            0x654b8b8db21b4082782566d9cc6aa65524e449a5da8b3d0484ef76349966f616) * radix256 +
          0xaac5baf597c145e6c5951d5e5aa7ce8a685833c7dcf8ac68c531d0d06b3495a7) : ℤ),
    q :=
      (((0x368963d5ff88b * radix256 +
           0x87ed1285547e945beb9657b14c4bdd8dbfa129efd22cc6c164db96ec57f38af7) * radix256 +
         0x884e9333b6279355b776f02f64d2387364c096b57e02d889a3a7a7ff6364ae6c) : ℤ),
    nUb := (0x1f130d4cfcc0fb29880a4e9c49c88954d5d : ℤ) },
  { k := 370, b := 705, Q := 723, N := 1,
    uLo :=
      0x1ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0xb9f87eb3de51 * radix256 +
            0x9f0f3d656518717e9c6542a92307f19cb4037bbb492ef24dc9374dc2b8e1df45) * radix256 +
          0x10544ddac0e4717cb6edc0abb0bd7a1359167b9f4d93db7c1acfcc1ddd113744) : ℤ),
    w1 :=
      -(((0x126c1addef1c2 * radix256 +
            0xd4f577a430b81b496fd05b1769a05c6a8c98ec017a739bf3c6d174e0c8e996f8) * radix256 +
          0x5fbcbd6702b7a76aeea72cef6336bd1e4d2545cd1a0b16c76e19930a0269bb7) : ℤ),
    w2 :=
      -(((0x1afcf807f03b1 * radix256 +
            0x6e6bdc924d1764eda3dc6646ab9ad29242ac971a0c40f693c6b7ea872c866021) * radix256 +
          0xf88dad30194581591e77bc7f76659b755bd7269012490a082ed67c85f0247d9) : ℤ),
    w3 :=
      -(((0x20a15f14ce0be * radix256 +
            0x96f673af13f2705e6d320ebc6a7e4b570e1a54a1f9c9183e2815d382f8a956db) * radix256 +
          0x1ad11f8df70469932270ba73a48dc897d32d7092a668d7c3587f71ecbbe39312) : ℤ),
    w4 :=
      -(((0xb9f87eb3de51 * radix256 +
            0x9f0f3d656518717e9c6542a92307f19cb4037bbb492ef24dc9374dc2b8e1df45) * radix256 +
          0x10544ddac0e4717c95642f67c1b4cabf8166a59a16fd9a78847ed5005b798361) : ℤ),
    q :=
      (((0x6cc92f2b1371 * radix256 +
           0x35e63a3ecb9fa9cad36b186e46986acdd89570463144a9a5fd9a271e1007b7b2) * radix256 +
         0xf5a77dfbaf47092a228fa8b43cef1528a5ef8e3a3f2d8ac1e904b51de1f56977) : ℤ),
    nUb := (0x1fab317962d5309c220d25e90cca012e80c : ℤ) },
  { k := 371, b := 710, Q := 728, N := 2,
    uLo :=
      0x1fffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2e66363392f69a * radix256 +
           0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
         0xf11824b135aebf29ec78cfe3294727f084790a794b5e5b6685452967f3bc978f) : ℤ),
    w1 :=
      (((0x498a85292216c2 * radix256 +
           0x85d1b6171935d7ab30a5a902a6b354c9b53f0d976d01a9a9d606cf1ea29f6fa2) * radix256 +
         0x2ced12c98b447eb50092d674341431031ae34e99deba651ca86ef3d137b3e2f9) : ℤ),
    w2 :=
      (((0x6bbc5a804a0f7b * radix256 +
           0x89fd216733c3faa0a3ff9deacf169f6f4a95187af6e65ecd86e542b24fed75aa) * radix256 +
         0x56e46fd2eedf171ea72c9e95d97cf76695d0771a9b236e38c7b893009ac50df6) : ℤ),
    w3 :=
      (((0x82425b2ca3ca19 * radix256 +
           0x7bf5dc206dd8c03cca85540032d5a9fa1fc10e81920d3a9ff6068e1c444f8896) * radix256 +
         0x4a01d70dd7514c4534c0ab98d73bcf62d1d923495dbc4eb64d22f5c32c1825b2) : ℤ),
    w4 :=
      (((0x2e66363392f69a * radix256 +
           0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
         0xf11824b135aebf25bd6e9e1f7b77e6cbcedbb08ac424a6babb603e343b62d761) : ℤ),
    q :=
      -(((0x1b244ef58f2028 * radix256 +
            0x4b3dd887f7970545e314662f21ddbdb4927c1380addcd39efec48baf926833e1) * radix256 +
          0x3bd4ee185595c5917cc85bb2adef83f021af1c4ca5cb8e703829d6e4bfe20da9) : ℤ),
    nUb := (0x2045d263084f1dfc4262ec0a4ef4c42d3d7 : ℤ) },
  { k := 372, b := 710, Q := 728, N := 1,
    uLo :=
      0xfffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2e66363392f69a * radix256 +
           0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
         0xf11824b135aebf29ec78cfe3294727f084790a794b5e5b6685452967f3bc978f) : ℤ),
    w1 :=
      (((0x498a85292216c2 * radix256 +
           0x85d1b6171935d7ab30a5a902a6b354c9b53f0d976d01a9a9d606cf1ea29f6fa2) * radix256 +
         0x2ced12c98b447eb50092d674341431031ae34e99deba651ca86ef3d137b3e2f9) : ℤ),
    w2 :=
      (((0x6bbc5a804a0f7b * radix256 +
           0x89fd216733c3faa0a3ff9deacf169f6f4a95187af6e65ecd86e542b24fed75aa) * radix256 +
         0x56e46fd2eedf171ea72c9e95d97cf76695d0771a9b236e38c7b893009ac50df6) : ℤ),
    w3 :=
      (((0x82425b2ca3ca19 * radix256 +
           0x7bf5dc206dd8c03cca85540032d5a9fa1fc10e81920d3a9ff6068e1c444f8896) * radix256 +
         0x4a01d70dd7514c4534c0ab98d73bcf62d1d923495dbc4eb64d22f5c32c1825b2) : ℤ),
    w4 :=
      (((0x2e66363392f69a * radix256 +
           0x3a93dd8f219ed2654d9142d384d5971522c2fa16bf24d60ad742436f10373bc0) * radix256 +
         0xf11824b135aebf27d4f3b701525f875e29aa5d8207c18110a052b3ce178fb778) : ℤ),
    q :=
      -(((0x1b244ef58f2028 * radix256 +
            0x4b3dd887f7970545e314662f21ddbdb4927c1380addcd39efec48baf926833e1) * radix256 +
          0x3bd4ee185595c2905ff64a03b345e713b6db5d2de030a669129c4640de198ca0) : ℤ),
    nUb := (0x20e2f8b0a0de46ecd4ad58d8d3f797a8e00 : ℤ) },
  { k := 373, b := 710, Q := 728, N := 1,
    uLo :=
      0x7ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x5ccc6c6725ed34 * radix256 +
            0x7527bb1e433da4ca9b2285a709ab2e2a4585f42d7e49ac15ae8486de206e7781) * radix256 +
          0xe23049626b5d7e53d8f19fc6528e4fe108f214f296bcb6cd0a8a52cfe7792f1e) : ℤ),
    w1 :=
      -(((0x93150a52442d85 * radix256 +
            0xba36c2e326baf56614b52054d66a9936a7e1b2eda035353ac0d9e3d453edf44) * radix256 +
          0x59da25931688fd6a0125ace86828620635c69d33bd74ca3950dde7a26f67c5f2) : ℤ),
    w2 :=
      -(((0xd778b500941ef7 * radix256 +
            0x13fa42ce6787f54147ff3bd59e2d3ede952a30f5edccbd9b0dca85649fdaeb54) * radix256 +
          0xadc8dfa5ddbe2e3d4e593d2bb2f9eecd2ba0ee353646dc718f712601358a1bec) : ℤ),
    w3 :=
      -(((0x10484b659479432 * radix256 +
            0xf7ebb840dbb18079950aa80065ab53f43f821d03241a753fec0d1c38889f112c) * radix256 +
          0x9403ae1baea2988a69815731ae779ec5a3b24692bb789d6c9a45eb8658304b64) : ℤ),
    w4 :=
      -(((0x5ccc6c6725ed34 * radix256 +
            0x7527bb1e433da4ca9b2285a709ab2e2a4585f42d7e49ac15ae8486de206e7781) * radix256 +
          0xe23049626b5d7e51c16c86e47ba6af4eae2367fb531fdc772597dd360b4c4f07) : ℤ),
    q :=
      (((0x36489deb1e4050 * radix256 +
           0x967bb10fef2e0a8bc628cc5e43bb7b6924f827015bb9a73dfd89175f24d067c2) * radix256 +
         0x77a9dc30ab2b821d8b95697694fa90b8a8144e45b7298a751ab88643fe3db821) : ℤ),
    nUb := (0x2182ad20e20dd6997947a927900ba6f7a24 : ℤ) },
  { k := 374, b := 710, Q := 728, N := 1,
    uLo :=
      0x3ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2a9cc593284c98 * radix256 +
           0xd38302a9fd59142492621f7206c9322f05dd4ab17a68df0c6609d05657b6711e) * radix256 +
         0xac7a362a5fc8ccb88b41dba6dd1a71d33918a74db8fdab74b8b97090a472ba1c) : ℤ),
    w1 :=
      (((0x4389fe839003c2 * radix256 +
           0x6cad32e91272d66fd95ed9f2ec37631338804b0fd6e42230ae4015822a6f8568) * radix256 +
         0xfcfa1609b5736f68688d736c72448ba6e47bc15226d036711742fca248a95d3b) : ℤ),
    w2 :=
      (((0x62f1623822060d * radix256 +
           0x45c450f4edac7e8fe96aae5dbcdf77b0b9b7265d4ab438a473137f99da0b92e5) * radix256 +
         0xcfbb12c054fa7d9bdabce8336028316207b86bfc5f3eaf6da1d95d852d66cb88) : ℤ),
    w3 :=
      (((0x77a0cb4cd17f6e * radix256 +
           0xdb88601ce1fc518c93a1f06f9aa91e5ae2dfba92ff0a22ebe430b4e4fbac612d) * radix256 +
         0x142ecf0a4150873971200731173d14fd2148085934021ee260702e6232def2dd) : ℤ),
    w4 :=
      (((0x2a9cc593284c98 * radix256 +
           0xd38302a9fd59142492621f7206c9322f05dd4ab17a68df0c6609d05657b6711e) * radix256 +
         0xac7a362a5fc8ccb8104dcbceea77a6ed50026c04e29ad779c63bb3cba9b6bc75) : ℤ),
    q :=
      -(((0x18ed38f067b729 * radix256 +
            0x992a303f1519c24b46fcba80e56e30e432a3005e5c7b43244836452bd2b9144a) * radix256 +
          0x507fdfdf55aaa3625ef6984a2e2d56f311ff2c19034da2511715f0b6ff248fe9) : ℤ),
    nUb := (0x2224f88ab5194ee2ae5a763a34011ad01c4 : ℤ) },
  { k := 375, b := 710, Q := 728, N := 1,
    uLo :=
      0x1ffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x3c1a52b3828ab * radix256 +
            0x51506554f685e0b63c10520265b7f48632dcbeae9e354b00140020852100c7af) * radix256 +
          0xd43ddb7cb99edc837cd8d9374b18baa02f8e7c46308f31593908a10cf17f6699) : ℤ),
    w1 :=
      -(((0x5f42bebc4d8a2 * radix256 +
            0xaaab8a65ed0e839e414ae72b9b0ce62844a6328382bf32da8d94d5974aec043a) * radix256 +
          0xf8fa7828faa2aae61ecdf9ab30955000694f071555809908fae83a3ad1175c57) : ℤ),
    w2 :=
      -(((0x8b8def8ea85a8 * radix256 +
            0xe2ed8b21dd9f8cf8e56202501c9de64aa71dbb8ef75ab3a12e146bf42169801c) * radix256 +
          0xcd8b07ddb7c364d67d181629168caa937c839c13e478d3f13e78f8a210b71bce) : ℤ),
    w3 :=
      -(((0xa8badea8053f0 * radix256 +
            0x8423327f188411dcc58dda7e650bf11dfa6f373a63461293b42ee2dea65dd3d7) * radix256 +
          0x884ebe97e78ae7653aa3bf671f5632ef732a46190e04303b5e6870a0f5d0c291) : ℤ),
    w4 :=
      -(((0x3c1a52b3828ab * radix256 +
            0x51506554f685e0b63c10520265b7f48632dcbeae9e354b00140020852100c7af) * radix256 +
          0xd43ddb7cb99edc83776d7cdd541af809b1ae98b03f960564724b876662f82fe3) : ℤ),
    q :=
      (((0x23286c08caff7 * radix256 +
           0x595b2510f688a2e8053a95293554f1a211c973d4e489e7da7994b51229eb3c8b) * radix256 +
         0x24bc9cac4103ce6a85943b6ac839d9c8cc572dbfefab64ae667c45a405c2f005) : ℤ),
    nUb := (0x22c9e3dd6905fc5dab5864317d4be1b3da4 : ℤ) },
  { k := 376, b := 710, Q := 728, N := 1,
    uLo :=
      0xffffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x3c1a52b3828ab * radix256 +
           0x51506554f685e0b63c10520265b7f48632dcbeae9e354b00140020852100c7af) * radix256 +
         0xd43ddb7cb99edc837cd8d9374b18baa02f8e7c46308f31593908a10cf17f6699) : ℤ),
    w1 :=
      (((0x5f42bebc4d8a2 * radix256 +
           0xaaab8a65ed0e839e414ae72b9b0ce62844a6328382bf32da8d94d5974aec043a) * radix256 +
         0xf8fa7828faa2aae61ecdf9ab30955000694f071555809908fae83a3ad1175c57) : ℤ),
    w2 :=
      (((0x8b8def8ea85a8 * radix256 +
           0xe2ed8b21dd9f8cf8e56202501c9de64aa71dbb8ef75ab3a12e146bf42169801c) * radix256 +
         0xcd8b07ddb7c364d67d181629168caa937c839c13e478d3f13e78f8a210b71bce) : ℤ),
    w3 :=
      (((0xa8badea8053f0 * radix256 +
           0x8423327f188411dcc58dda7e650bf11dfa6f373a63461293b42ee2dea65dd3d7) * radix256 +
         0x884ebe97e78ae7653aa3bf671f5632ef732a46190e04303b5e6870a0f5d0c291) : ℤ),
    w4 :=
      (((0x3c1a52b3828ab * radix256 +
           0x51506554f685e0b63c10520265b7f48632dcbeae9e354b00140020852100c7af) * radix256 +
         0xd43ddb7cb99edc837a232b0a4f99d954f09e8a7b38129b5ed5aa1439aa3bcb3e) : ℤ),
    q :=
      -(((0x23286c08caff7 * radix256 +
            0x595b2510f688a2e8053a95293554f1a211c973d4e489e7da7994b51229eb3c8b) * radix256 +
          0x24bc9cac4103ce66967a5c1c525a18dfc1fbce1282cafc29778c7c3c39f10e3c) : ℤ),
    nUb := (0x23717820e5015e7b1537e4905bcbd850000 : ℤ) },
  { k := 377, b := 710, Q := 728, N := 1,
    uLo :=
      0x7fffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x44512b82816156 * radix256 +
           0xf16e2a050fd0eeee32d46e98448629c2dace2a9fc0233e6c54d77a6bec4c4557) * radix256 +
         0x54725b0938fff60a446a776abc665427d5a70e7be1c139bd9fa772d63396e473) : ℤ),
    w1 :=
      (((0x6c47adb5d042ce * radix256 +
           0x7494e019dc83db7c1b0bff01bdbdd79f7d99ada6a3dc21add359976f2e05271a) * radix256 +
         0xd9f2281ff4228c6d2d631c19611763890125feb0f4bc9d00f58a97fbf8ecd137) : ℤ),
    w2 :=
      (((0x9ea0985798dd80 * radix256 +
           0xc87c54ca98a14be3f361895d54c5ec1e593850347f55b4a9fab709f768be6a1c) * radix256 +
         0x69747d38126cfb96ae0b3c79786f45153ae4011c8c032b0ce2a174f53e6f0a2) : ℤ),
    w3 :=
      (((0xbfca4eafd03f7b * radix256 +
           0x41dbc5f3bc614d8f96580c5a298fe2faebacdfe32b78def14bd4c74038f38eaa) * radix256 +
         0x9757bd15a936d31561dbb095ad015703c32f8dd011be7ed794abb74fcfd3ef00) : ℤ),
    w4 :=
      (((0x44512b82816156 * radix256 +
           0xf16e2a050fd0eeee32d46e98448629c2dace2a9fc0233e6c54d77a6bec4c4557) * radix256 +
         0x54725b0938fff60a2bc694ef844516251f02f5543483a1d9ce81d8198f4d88b4) : ℤ),
    q :=
      -(((0x27f682334ee177 * radix256 +
            0x8326b614ccb2ec8de83790697937addca2cb8306e3b8e3417e821d0341b8e1c3) * radix256 +
          0x857fcd16bb229686f8d2c65a20027b59ce53c0f149205a0418ec4690e0b2dda3) : ℤ),
    nUb := (0x241bbe75db04b327b1be49fcff0b80c16bf : ℤ) },
  { k := 378, b := 710, Q := 728, N := 1,
    uLo :=
      0x3fffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x6a51efdf7442a8 * radix256 +
            0x834f4f07b5562b2ef131cd5a9d416b51780095794ddfe517287c4d8d89e7aff0) * radix256 +
          0xc22b3c7e254f00000229e7c7115c4a56419c5b035730446145fba59707aee79f) : ℤ),
    w1 :=
      -(((0xa88368d4d1b730 * radix256 +
            0x27e38b89bb358b702ac758ecad40af9b039273d5cbaacd2c2e65662118223117) * radix256 +
          0xc3e262c2d6e5f7166f72d34a8dd7b0104dd83bc4b2f9592b7962bf6870808399) : ℤ),
    w2 :=
      -(((0xf6de17b57d0e2f * radix256 +
            0xbe6c1426f6f44a47dd27232e52d893ec5c180d8eaf0f08434d4e4c1b4f9adfa6) * radix256 +
          0x5f041c85afad30c53f23ff15446aaaf818d7fe3ad24e2055659c7e50c4c3cd9) : ℤ),
    w3 :=
      -(((0x12a7a68cf672f60 * radix256 +
            0x27326c817c0dab1e0301c6b1eba4bd4f33773b5c2383cb3c8085f66a5ce293d2) * radix256 +
          0xd348f90483eb78b615b806176e093113ffa38366ef1373fb2aa0a1b1c1821aa6) : ℤ),
    w4 :=
      -(((0x6a51efdf7442a8 * radix256 +
            0x834f4f07b5562b2ef131cd5a9d416b51780095794ddfe517287c4d8d89e7aff0) * radix256 +
          0xc22b3c7e254effffeefd81ee13f5af7587809338c3693ad2de4c685e0727c719) : ℤ),
    q :=
      (((0x3e3178f55d7487 * radix256 +
           0xa4943c8205df604139958b920fff44498b91de5c7dcae81505e918938e3a8127) * radix256 +
         0x1b72644b196f732901a6044ac0cac2b27000fb18c321ac304e3f121d9c7009d) : ℤ),
    nUb := (0x24c8c015fabdd53a40306a60dcb077a9c9c : ℤ) },
  { k := 379, b := 710, Q := 728, N := 1,
    uLo :=
      0x1fffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x299c436a2fcc51 * radix256 +
           0x9402ce974b14dc88660aaab7d405c446efc0a22614c85e2a73ff48b0f0fdf94f) * radix256 +
         0xddfd6adfe134dcce317c139b2760bc888d3f917afab78f91ea57b76dcb423aee) : ℤ),
    w1 :=
      (((0x41f3701cd8d4f6 * radix256 +
           0x908d79c0417c6cb06b7b6c07f02bc9ef5b7bbe9a495f731d882a424b0874561c) * radix256 +
         0x9bb4ec30a10258f3d86d81ed9b91a17734fa94cdd154808edb59886621ab7890) : ℤ),
    w2 :=
      (((0x609dca1e0cec0a * radix256 +
           0x94860b942823045a8740c8d6f02ec715c6005a621dc2727e12ee19d70bf0f726) * radix256 +
         0x5ef0fa387f2da9ec2a4dccb65f00e43d9648b8a367263b5358e1a5beb36f7452) : ℤ),
    w3 :=
      (((0x74d0af151c77de * radix256 +
           0x80852a9aaf7f74bca3bd34d1de605cd0ac478a3b9cf4440ce30c78a6689c55f3) * radix256 +
         0xab82fb03b06b024b12869f51b9a8b848589df242b4f79c39963a83f65c1bbc9d) : ℤ),
    w4 :=
      (((0x299c436a2fcc51 * radix256 +
           0x9402ce974b14dc88660aaab7d405c446efc0a22614c85e2a73ff48b0f0fdf94f) * radix256 +
         0xddfd6adfe134dcce2dbb94204cf3df511c43ed74e26f7d61a6c8262360d20084) : ℤ),
    q :=
      -(((0x18572cb2a908a4 * radix256 +
            0xfc8aab28f66790280570c1501c2605a86bbb1c74349714f3142af99a17765ccc) * radix256 +
          0xbdb78150bfcd7c2b2c2cffbfd5b3b72c39fbaef53b525eab039441cb9cdf3043) : ℤ),
    nUb := (0x2578865424bd9d019dbd0c8ac1d8d603082 : ℤ) },
  { k := 380, b := 710, Q := 728, N := 1,
    uLo :=
      0xfffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2ff5ffa0509773 * radix256 +
           0xc7f2ee1fb495341ca444b96357869ae6bf52ea9016ac5a70c14f913f018bec86) * radix256 +
         0x4cff1167e62720a8cf4888ab76964227babcf71aabb0de3c076406d08e941628) : ℤ),
    w1 :=
      (((0x4c042ad230a6a1 * radix256 +
           0x51fd5effdad93df51e9b381c23460ac3fcc44e9adec9b4388b523a650c784106) * radix256 +
         0x9e8ad10d305bcb851765301f376f12cab9c010813bf4a48e7abd2b10c5f804cb) : ℤ),
    w2 :=
      (((0x6f5ca137e168e9 * radix256 +
           0xe5bd96a6d843d88547117f69c61df4e5842cf587affc4bbbc6019117a01e66b1) * radix256 +
         0xdd99171ce361e9581681f74b35bea7d33e75a8ede2f4df673996659d494eff5e) : ℤ),
    w3 :=
      (((0x86a4b31b39a1df * radix256 +
           0x111caf180c2389040d807baebbee2068711249e88f2d4dbe3f4c6db20c46f9ca) * radix256 +
         0x90ac0e0579f205fbb0b1e558a55832cef85b5b6ed469ba8140febe0139f58288) : ℤ),
    w4 :=
      (((0x2ff5ffa0509773 * radix256 +
           0xc7f2ee1fb495341ca444b96357869ae6bf52ea9016ac5a70c14f913f018bec86) * radix256 +
         0x4cff1167e62720a8cd1efd68afd70fb5fe21499ad12753036e1bd1f72ee88c59) : ℤ),
    q :=
      -(((0x1c0e2b31e00f2d * radix256 +
            0x8a0a70e0264409d87a567eb8cbbf6fdd3d71640ac81d59c7ca02a9260aec5480) * radix256 +
          0x518bbfa54a34aadf78bbc44c4a3ee66d93580e59f682d4273f89c6445ac991af) : ℤ),
    nUb := (0x262b1a9c9debf2465bf55e760120ae9ea00 : ℤ) },
  { k := 381, b := 710, Q := 728, N := 1,
    uLo :=
      0x7ffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x41d351d24759a6 * radix256 +
           0x6c501f071e6b355c11952cc8a1a598f5835ffd013d97b22d5c0ba57da901f862) * radix256 +
         0xbb6a8f9969a4682e0498ec90cb69af6d4949c8d47e99ae33c71ceb9edab1d71a) : ℤ),
    w1 :=
      (((0x6854b5ad67b445 * radix256 +
           0x56372367fcbcea5339ef158ae06e0725e1401563e35631a408128a3385594147) * radix256 +
         0x14fb240c7a29b712a67b04f45e419fe3b95e85b39da27be5a265ed00c998417f) : ℤ),
    w2 :=
      (((0x98d78d6d56fe5e * radix256 +
           0xf7e6a050ead6d98c7451959b8717b9b785e9c67497915f495a7b958110a66b0d) * radix256 +
         0xdd24857461bc20cf048d218a511ae8995d25f9e8cb9c1713a38d33119037cebb) : ℤ),
    w3 :=
      (((0xb8cba2938c67c5 * radix256 +
           0x345c690d00ffb1d95dad53eff464b6ea6b50d91c033a95e9ee5229cc7fd894ad) * radix256 +
         0x3c20faab11715863621c947510edfa98ef1a3390b814e20db49b4fe7c1a3d07b) : ℤ),
    w4 :=
      (((0x41d351d24759a6 * radix256 +
           0x6c501f071e6b355c11952cc8a1a598f5835ffd013d97b22d5c0ba57da901f862) * radix256 +
         0xbb6a8f9969a4682e031d0f4dfcef4390cb33351fe5e4792d83e10980bdabaebd) : ℤ),
    q :=
      -(((0x268163db205a9e * radix256 +
            0xe9e70460de51b4f72859e8c23ec86e305de01862a5be7f76ac06e4b5dc5748e4) * radix256 +
          0x5990947310854ee6d3c40b34fd42269b9c248d5655bc919ff932234232acc94a) : ℤ),
    nUb := (0x26e086754341bf12efa7b159cf0ad63e218 : ℤ) },
  { k := 382, b := 710, Q := 728, N := 1,
    uLo :=
      0x3ffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x151fed6a57955d * radix256 +
            0xcc8149e6710cdcb2b92dd5ceb50ae59e756f5fa5826c6fbee926cc921aaffa6a) * radix256 +
          0x5a43c2cdaabcd2c2a6f192f5efca55956be17bb3aaacd5dd00b09018160cdf7f) : ℤ),
    w1 :=
      -(((0x217b5cb55351a8 * radix256 +
            0xa64ab499f6cbbc5e420898424a2c5b0e84755abbed1383132eb8d731f2b342df) * radix256 +
          0x5aa5964522c26f3d987dc88e33fc5896d54bed0cc03449a39646f4e01dc9c742) : ℤ),
    w2 :=
      -(((0x310cd18e14b120 * radix256 +
            0xfae22d38ee18ac31b2132c083241ead932e61503b33842ca18e3fbfa02d2811d) * radix256 +
          0xbf36e219a3d1e8dd9bf02b6e42dfe3e551002f4a11c8f760f532bbef0195b93a) : ℤ),
    w3 :=
      -(((0x3b4df8bbcaaf71 * radix256 +
            0xb93aaaf00d44fa5785f59cdde5a67304ce9612735a3feb17dc99726a973f9a26) * radix256 +
          0xec037bdf0ba774f148f8638d120d0660bce86f4f695d04cd59f7c3804fe0b9c0) : ℤ),
    w4 :=
      -(((0x151fed6a57955d * radix256 +
            0xcc8149e6710cdcb2b92dd5ceb50ae59e756f5fa5826c6fbee926cc921aaffa6a) * radix256 +
          0x5a43c2cdaabcd2c2a6b49efb08565795e915ccdab2df3bd51d0f405868918ef7) : ℤ),
    q :=
      (((0xc5b6f4afbbc4a * radix256 +
           0xd9c96ab385bedfab88dac273952175700f05fb166aa7135445920a9fd8034875) * radix256 +
         0x61d37778059c7b4bf20cb431e30af26428c120981e3979d7d3000da64a0176) : ℤ),
    nUb := (0x2798d37dbdc8f2959e70b8a3de882532754 : ℤ) },
  { k := 383, b := 710, Q := 728, N := 1,
    uLo :=
      0x1ffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x1afd0b81b65ffc * radix256 +
           0x516cb338ce0fe60a812e5953d99dbf90d2c03c27b6b2811c4b235052e7033e42) * radix256 +
         0x1e212d2407c53e71cab424ebd6e293257f518b78041555925e0d265327ec4ad7) : ℤ),
    w1 :=
      (((0x2ac693c0a6de16 * radix256 +
           0xad7a61f1c910a1b9c1a480366aaeca96e3a527aa1c581b28943bfcf0fdb7fe88) * radix256 +
         0x88f7f2e867e018537cf3eb14623d68503f6f6db0e918db2f5697161ba8cb35e6) : ℤ),
    w2 :=
      (((0x3eaa4e3a1277a6 * radix256 +
           0xa253b549e2a50f1893a3910fcac109ba7e64fd272067deddf51c9ad75f3ac16e) * radix256 +
         0xeb1853a4f7f97b605b931c5baf4cce7d26284573dd6714e3adf913b05a7d12f4) : ℤ),
    w3 :=
      (((0x4bc4242ef4d22d * radix256 +
           0x869f704bb2a70d04859f29ad43db37fa1f63923886ca19c08642664ec16ee558) * radix256 +
         0x5cdd167a1cc6831cb773f2ecc844a4a50b1df130bb06b197154b367076e07432) : ℤ),
    w4 :=
      (((0x1afd0b81b65ffc * radix256 +
           0x516cb338ce0fe60a812e5953d99dbf90d2c03c27b6b2811c4b235052e7033e42) * radix256 +
         0x1e212d2407c53e71ca8d3546bfc85c8d3328470c65f76a4a33daaf7e47617a0c) : ℤ),
    q :=
      -(((0xfc9883ef07e1a * radix256 +
            0x5c0daeb8fb00bbaf407626e291110b0610e4eb8265a59a0c4918ac9e16b4c046) * radix256 +
          0x6ad6c5c4601ad9e1ec25744f905558f6aad04a3f582b6196623ea2fe649eb8ea) : ℤ),
    nUb := (0x28540b6fb6e2c36f515789014f58616f45d : ℤ) },
  { k := 384, b := 710, Q := 728, N := 1,
    uLo :=
      0xffffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0xa2288df372d08 * radix256 +
            0x14cf5aace8b722218f75f3a42e61d704bf7fc2cd4f9c4d8cd32a16b2bcd7ffb0) * radix256 +
          0xafcb7371e341161cfc160572c3882683478986dcc93128c9fad09a4d480c05ee) : ℤ),
    w1 :=
      -(((0x10103d7997431f * radix256 +
            0x4ca526e64a9d3f9c228743189e7f8849f97bd0692d3b1408dc9eeadc07a4da5c) * radix256 +
          0x9c9f9eaba631a5d3028eed0c50f20c9408e2891a88e1ef3dc91b37d43a648650) : ℤ),
    w2 :=
      -(((0x178852aa4a4acf * radix256 +
            0x14202f83651bf298632fe2c05c77729d5725795c1683b8359714555e188b869b) * radix256 +
          0xaf5314864e75d76d7070f6247ee746dd2456cf3486d0db0b6e65fcb92d4a52e) : ℤ),
    w3 :=
      -(((0x1c73c79649cbf5 * radix256 +
            0x715b67b04cebae5c6aaf9a68db15664bca3d4a3e7749d1ff87c6fbe6031cc720) * radix256 +
          0xe581389c0d403ffd9e8aeb291dc58d672d74ab45c523b25c53f18491d92a46e3) : ℤ),
    w4 :=
      -(((0xa2288df372d08 * radix256 +
            0x14cf5aace8b722218f75f3a42e61d704bf7fc2cd4f9c4d8cd32a16b2bcd7ffb0) * radix256 +
          0xafcb7371e341161cfc0eb5e31c9b8ac847aca0808ee9142b748517b520b90bb0) : ℤ),
    q :=
      (((0x5edb49a601617 * radix256 +
           0x37d5cc3961e61d7a93114f74701db14539fc0d9bdd9ec67c0974d4294accdaab) * radix256 +
         0xecd42b39c2f08fb6115f301a1580bddc37af1dbdf9278420b0de5109930e4027) : ℤ),
    nUb := (0x2912381f0cd460c272c8949900000000000 : ℤ) },
  { k := 385, b := 710, Q := 728, N := 1,
    uLo :=
      0x7fffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x331bd2ed69d9a6 * radix256 +
           0xa84b721febb0745b1635e8c6ac07387ee94d15b723f2b67156d221d8c4538df6) * radix256 +
         0x531087c184a13451f38847661aa87adc56c0070a960d8637aa1844a93ca11b67) : ℤ),
    w1 :=
      (((0x51015ecc3169e7 * radix256 +
           0xa68dad057971e1bcc2cd79aa9c87a0d5106af81df841c83bde4762a59871fd5f) * radix256 +
         0x3d8417f304c73e20447220a91440ca5fbcbb665f4fc345c40dc15f8c1a9160cb) : ℤ),
    w2 :=
      (((0x76abb2c943f178 * radix256 +
           0x2ad9da03c25c7cf0c6a7893b975b7b580ebbbc3fa416d90e7fff53a72659efac) * radix256 +
         0xfd5985709f02b8ba56a2f2457839349bc9c763758d4716b98bdbbbb681f31cf7) : ℤ),
    w3 :=
      (((0x8f7af0018ce3be * radix256 +
           0xdc62c20fe737b006d5bda538ad97a01762afed1679931a088b05f613ec81ccee) * radix256 +
         0x3d95e93f8cc49a6ff468127aec84990a604248c73e91c399b3082ecba75bd4d8) : ℤ),
    w4 :=
      (((0x331bd2ed69d9a6 * radix256 +
           0xa84b721febb0745b1635e8c6ac07387ee94d15b723f2b67156d221d8c4538df6) * radix256 +
         0x531087c184a13451f375d8682877e25bc9f529a5f3d2fdac1ff3376ec3c2bd6d) : ℤ),
    q :=
      -(((0x1de58bdec79040 * radix256 +
            0xfe423ae58dc16d61ac9790e3f0806856271de266d44f11ca877540ccd41e6f68) * radix256 +
          0xea739031802609ce6c77c230ff919a55da8e4f1739348576e30b8b9f8a54bf17) : ℤ),
    nUb := (0x29d3637a079a4154fe43e19a550deccbddc : ℤ) },
  { k := 386, b := 710, Q := 728, N := 1,
    uLo :=
      0x3fffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x331bd2ed69d9a6 * radix256 +
           0xa84b721febb0745b1635e8c6ac07387ee94d15b723f2b67156d221d8c4538df6) * radix256 +
         0x531087c184a13451f38847661aa87adc56c0070a960d8637aa1844a93ca11b67) : ℤ),
    w1 :=
      (((0x51015ecc3169e7 * radix256 +
           0xa68dad057971e1bcc2cd79aa9c87a0d5106af81df841c83bde4762a59871fd5f) * radix256 +
         0x3d8417f304c73e20447220a91440ca5fbcbb665f4fc345c40dc15f8c1a9160cb) : ℤ),
    w2 :=
      (((0x76abb2c943f178 * radix256 +
           0x2ad9da03c25c7cf0c6a7893b975b7b580ebbbc3fa416d90e7fff53a72659efac) * radix256 +
         0xfd5985709f02b8ba56a2f2457839349bc9c763758d4716b98bdbbbb681f31cf7) : ℤ),
    w3 :=
      (((0x8f7af0018ce3be * radix256 +
           0xdc62c20fe737b006d5bda538ad97a01762afed1679931a088b05f613ec81ccee) * radix256 +
         0x3d95e93f8cc49a6ff468127aec84990a604248c73e91c399b3082ecba75bd4d8) : ℤ),
    w4 :=
      (((0x331bd2ed69d9a6 * radix256 +
           0xa84b721febb0745b1635e8c6ac07387ee94d15b723f2b67156d221d8c4538df6) * radix256 +
         0x531087c184a13451f37f0fe721902e9c105a985844f041f1e505be0c0031ec6a) : ℤ),
    q :=
      -(((0x1de58bdec79040 * radix256 +
            0xfe423ae58dc16d61ac9790e3f0806856271de266d44f11ca877540ccd41e6f68) * radix256 +
          0xea739031802609ce5eba0538f5ad412ce6aa45e84a9266c7686cd9de7091b13a) : ℤ),
    nUb := (0x2a9797898e024018e812b843876c87966ac : ℤ) },
  { k := 387, b := 710, Q := 728, N := 1,
    uLo :=
      0x1fffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x459c1e7b5dbb8c * radix256 +
           0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
         0xfc345c8347f33a7062e27cf33fbc50516355ea1196d18853a4e136895f6c01ce) : ℤ),
    w1 :=
      (((0x6e543871a725b9 * radix256 +
           0xe16c650eadfd58aaa9568c8f4bd34e9b397355cc7b270491e1897cf588fa30b9) * radix256 +
         0xaec4dddb9101ea546a1243cf13563b243d7b931abbe44723cc1d822a5fb03b94) : ℤ),
    w2 :=
      (((0xa1a108fdcccc4e * radix256 +
           0xbacf44c19fd1f7fa17b0c1c90d9ffe851ee2a4ab1bdb3e413e7c739e9504821d) * radix256 +
         0x697199d8626f3ed9ef600657c24b9971873e7691983a80b079bed2fe8d2ce8dd) : ℤ),
    w3 :=
      (((0xc36b6623b909ba * radix256 +
           0x15204c3ff1474bee5e99a77bf1ec599e70c363ad884b5e3819d930a6df4ab7f7) * radix256 +
         0x3c792045552a94b0627c399743040d797cd175aa5dc676225dc89a6ebcf45173) : ℤ),
    w4 :=
      (((0x459c1e7b5dbb8c * radix256 +
           0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
         0xfc345c8347f33a7062dc36234a57e4b23d6a2eae36c27beffbf9d7864a6270be) : ℤ),
    q :=
      -(((0x28b819f6496a2d * radix256 +
            0x943d0ae3105b58c146857acdff4cb540c625de67efd7011dffa4095333ae2bdc) * radix256 +
          0xb2908158490eafe4109e2e01387e4bf5d506905b7baf5c8ff2e50f97f1f987d1) : ℤ),
    nUb := (0x2b5ede715b0cb56e035905828b790529f61 : ℤ) },
  { k := 388, b := 710, Q := 728, N := 1,
    uLo :=
      0xfffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x459c1e7b5dbb8c * radix256 +
           0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
         0xfc345c8347f33a7062e27cf33fbc50516355ea1196d18853a4e136895f6c01ce) : ℤ),
    w1 :=
      (((0x6e543871a725b9 * radix256 +
           0xe16c650eadfd58aaa9568c8f4bd34e9b397355cc7b270491e1897cf588fa30b9) * radix256 +
         0xaec4dddb9101ea546a1243cf13563b243d7b931abbe44723cc1d822a5fb03b94) : ℤ),
    w2 :=
      (((0xa1a108fdcccc4e * radix256 +
           0xbacf44c19fd1f7fa17b0c1c90d9ffe851ee2a4ab1bdb3e413e7c739e9504821d) * radix256 +
         0x697199d8626f3ed9ef600657c24b9971873e7691983a80b079bed2fe8d2ce8dd) : ℤ),
    w3 :=
      (((0xc36b6623b909ba * radix256 +
           0x15204c3ff1474bee5e99a77bf1ec599e70c363ad884b5e3819d930a6df4ab7f7) * radix256 +
         0x3c792045552a94b0627c399743040d797cd175aa5dc676225dc89a6ebcf45173) : ℤ),
    w4 :=
      (((0x459c1e7b5dbb8c * radix256 +
           0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
         0xfc345c8347f33a7062df598b450a1a81d0600c5fe6ca0221d06d8707d4e73946) : ℤ),
    q :=
      -(((0x28b819f6496a2d * radix256 +
            0x943d0ae3105b58c146857acdff4cb540c625de67efd7011dffa4095333ae2bdc) * radix256 +
          0xb2908158490eafe40bea1dd680be5133ea8bfa64006893e1e1845d1e03a3a953) : ℤ),
    nUb := (0x2c2942703394bc708cd6af53a29c6399600 : ℤ) }
]

private lemma certs_359_388_ok :
    checkFiveDBatch 359 388 certs_359_388 = true := by
  decide +kernel

/-- For $359 \le k \le 388$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_359_to_388_le_620 {k n : ℕ} (hk_lo : 359 ≤ k) (hk_hi : k ≤ 388)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 359 388 certs_359_388
    certs_359_388_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
