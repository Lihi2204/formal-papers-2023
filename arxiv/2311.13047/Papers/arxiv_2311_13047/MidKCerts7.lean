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
# Certified 5D LLL Bounds ($n \le 620$) for $239 \le k \le 268$

Verifies 5-dimensional inhomogeneous LLL certificates for $239 \le k \le 268$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_239_268 : List FiveDCert := [
  { k := 239, b := 685, Q := 703, N := 3,
    uLo :=
      0x10000000000000000000000000000000000000000000000000000 * radix256 +
        0xeeffffffffffffffffffffffffffffffffffffffffffffffffffffffff,
    uHi :=
      0x10000000000000000000000000000000000000000000000000000 * radix256 +
        0xef00000000000000000000000000000000000000000000000000000004,
    w0 :=
      -(((0x232a95a9a * radix256 +
            0x9e01c6f74ad047f07debfd0790710761a6e05f23fe58010a94966748ec1eab9) * radix256 +
          0x1b00e481b2feb48027a594ed455125f91101c071a0ce1295e2412325b0319886) : ℤ),
    w1 :=
      -(((0x37bcc24fe * radix256 +
            0x499355db87228c325d9fa49e03ae3f5f4b9e9563c2023b025089dfa89fcb603c) * radix256 +
          0x2165ef96634e956042c556a957f548ab1083cd28275d2b5af4a0036f57cd9f59) : ℤ),
    w2 :=
      -(((0x51a75aa9e * radix256 +
            0x2d0d9fae515896fd33533f4aa7473a7362d503ab8fead1de63965098753b9089) * radix256 +
          0x449c484def23e130f90f4a31a35555afa629602c57b78e93ef2ba78270f3e1ad) : ℤ),
    w3 :=
      -(((0x62b973431 * radix256 +
            0xf5eef943416fc5951127e456f444184ef2199c6351dfa77835ef00ec8eb373c4) * radix256 +
          0x81c049c447168fdb66f41730f6c59146a07441ca68b38a3cc946a99c421f3132) : ℤ),
    w4 :=
      -(((0x232a95a9a * radix256 +
            0x9e01c6f74ad047f07debfd0790710761a6e05f23fe58010a9463ab4cf88491c) * radix256 +
          0xd8d2a0424fc8c03235c5fdf0e67ec86bdb97e1b08e4239e9e1535b9c8ecf2667) : ℤ),
    q :=
      (((0x14922ca64 * radix256 +
           0x3fb3396c127587b355c0e4cd8aa72ee931308f71821cbaf1aa2eeb22d9a632a2) * radix256 +
         0xdfd5785912dbbb99b67eac61111e9f3d60b75089abd975aca50a9e83b727f7ad) : ℤ),
    nUb := (0x12f8de7b9b34328a663309e4765a952000 : ℤ) },
  { k := 240, b := 685, Q := 703, N := 3,
    uLo :=
      0x8000000000000000000000000000000000000000000000000000 * radix256 +
        0x3bfffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000000000000 * radix256 +
        0x3c00000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x9fa7dccb * radix256 +
           0x664be5cddf6de90574809f40117041c76c3fb86d3c3cdd6bb5ddd87eaa327d38) * radix256 +
         0xdcdc9b52ed68730ea220dcba1b7ffbdf868e9ca259232bb46adacdc59e5a0765) : ℤ),
    w1 :=
      (((0xfd0c5e8e * radix256 +
           0x973efd8b9af2ac1b7cddef3d12223ce692fb00b89244b7fadf198f4bdbf23454) * radix256 +
         0x1f919e8e9b43c0d9f3561048cd34232014941cf60124eef63c34685c985ce19) : ℤ),
    w2 :=
      (((0x172b58699 * radix256 +
           0x7c5c2d003231603db828d6a3a95517f690afbbdb04761e97487f577d2c0cbb1f) * radix256 +
         0x5d166a87a09fc6f65b5b9f41c0b83ba0662db8849b4b76c7ea870af5a39f8cf5) : ℤ),
    w3 :=
      (((0x1c035d305 * radix256 +
           0x8647f1266f66c92f774b167415e02f4242407406d90734df5b6336d9ef7a68f2) * radix256 +
         0x78e80208ee8425332c3699ed1251edf2daae4765679c16b3a3e5771796333ddb) : ℤ),
    w4 :=
      (((0x9fa7dccb * radix256 +
           0x664be5cddf6de90574809f40117041c76c3fb86d3c3cdd6bb5dd6553d922316b) * radix256 +
         0xe292c36d78473d853b25bac13fa181f2309785e7d04a1fa04ca190395203f4f5) : ℤ),
    q :=
      -(((0x5d6481c3 * radix256 +
            0x30f317bdbb84c316085d4ffd00b1fb1f26bb484b5607da8f29a6a237f3e0c112) * radix256 +
          0x2cffedf1ba207ce442e50e53e633cda949ca145a131ac8a692ced4eff7ae9247) : ℤ),
    nUb := (0x1388eb2672659fa0afb443920000000000 : ℤ) },
  { k := 241, b := 685, Q := 703, N := 3,
    uLo :=
      0x4000000000000000000000000000000000000000000000000000 * radix256 +
        0xf0ffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000000000 * radix256 +
        0xf10000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x502a003af * radix256 +
            0x5a7ae2076cfe8e1b8ea8bd4e9d5f9ad822031d08348677ba5e33da5a858c58d2) * radix256 +
          0xd1ac22b77fca0d5189ef67a491a97cae27a70940ea33ffb9d625ed8a590dec0e) : ℤ),
    w1 :=
      -(((0x7f0e9a13d * radix256 +
            0xf16ea1dd0ccce4fac2731f7aa36a102bcb4aa4bc9ef3249c2432145a9b3f5fd6) * radix256 +
          0x174d54a99eac3cb126f768316d86006badf53b56c98fba76709db1d7f04027cf) : ℤ),
    w2 :=
      -(((0xba229c469 * radix256 +
            0x882b8665e6f5dadff9f49e74771f2f3867b30963fff9a157490b4ee42d7c503a) * radix256 +
          0xe8e30b1d3244f608af42d0571ee8891f1b48bac0eaaa66e1f89f4ab3d4277353) : ℤ),
    w3 :=
      -(((0xe10c8a4ce * radix256 +
            0x9e1fb6795ba5608f83e2f771b271d828529bc424fbb41281b6376258146d7f96) * radix256 +
          0x79521aa82e8622b3c258e060693d3275fac7b639e95bb36f918a75d9b7a67c9e) : ℤ),
    w4 :=
      -(((0x502a003af * radix256 +
            0x5a7ae2076cfe8e1b8ea8bd4e9d5f9ad822031d08348677ba5e320bbe90e30e23) * radix256 +
          0xe34182159e8d3eeb4813d7be59dbafbe7c75e0ca947d0f71989f07b4cb068bb8) : ℤ),
    q :=
      (((0x2ee499d8e * radix256 +
           0x96f3bfd59fce56df33ca622c060a7553a94787b46a6cace1c7ad836583875219) * radix256 +
         0x8bb448dd70e7f15fadba28838d0f932e7577eb131de946e0b79d278aa7cf9c67) : ℤ),
    nUb := (0x141c9d596e2cb3fa052bffecfcade6e000 : ℤ) },
  { k := 242, b := 685, Q := 703, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000000000000000 * radix256 +
        0x3c7fffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000000000000 * radix256 +
        0x3c8000000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x41fb4864e * radix256 +
           0x839dfb369ccfc8311746ff96c4a9f1458a1e64c2d8c3eeda14be40eeaca3ae86) * radix256 +
         0x443d139cb4873aec39d2266c851b711efca03d49d837b95798f7dbd6c650ce7d) : ℤ),
    w1 :=
      (((0x68940cc06 * radix256 +
           0x647c35a4e15a07434e5c618f77e331b1d3d0b136fbd282c09324664d2ac9cf3b) * radix256 +
         0xb1576f31d778d7022d036e438cceb07e32be5d8984621c18edb0a29da78b6e0e) : ℤ),
    w2 :=
      (((0x99345814d * radix256 +
           0x97ff36f92df5a07584acdee5f7a87a94333b8028c5e498563f4fb276659c0ed1) * radix256 +
         0x195665ef4e038a7d40efe29ff59daf06a28a023b5b79abd59763a68a06bd6ea8) : ℤ),
    w3 :=
      (((0xb93bd36cd * radix256 +
           0x8420081b4ec85d38df51cb2b6077bb1b6c6b4c0210b11f219aee4114a8ac18c2) * radix256 +
         0x4928c1ad317122c11f3e42a60b537bbf29af68da0e2b9b79f6c4abb3a33c3834) : ℤ),
    w4 :=
      (((0x41fb4864e * radix256 +
           0x839dfb369ccfc8311746ff96c4a9f1458a1e64c2d8c3eeda14bd828cbc0afc2d) * radix256 +
         0xba15ff5ad9dca55190083ec6432b5d651425c707ec1ad32538723634f23dc950) : ℤ),
    q :=
      -(((0x2698c45b7 * radix256 +
            0xe0de3a6e448a3f12371561f8b339406c49b24c74230e93e67f1861ba126fc2ee) * radix256 +
          0xc3b0529184a5008c3d37267d6d75b715db6ed6a1b88defed8ec9b3e3b495d5ba) : ℤ),
    nUb := (0x14b408b0ff87c60f02b36330875ff00000 : ℤ) },
  { k := 243, b := 685, Q := 703, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000000000000000 * radix256 +
        0xf2fffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000000000 * radix256 +
        0xf3000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x68290a88 * radix256 +
            0x7a1928ade72fd3a85e8eed672394962ceea361fe1840a918763b1a8eecf10aa4) * radix256 +
          0x27708319a3aca1df31213610190b258271892eeb73d3d2e8091aafab69547f62) : ℤ),
    w1 :=
      -(((0xa517171d * radix256 +
            0x92321bd493de2cacc55227f856c9e17f9df5d2cd7cb93764a0e8cfe9cd9a5d32) * radix256 +
          0xa23f7d0a530531fd48ba1e3125639f3d5780667b3273f48d088cde083e1d3779) : ℤ),
    w2 :=
      -(((0xf1da4ee5 * radix256 +
            0x446880be3c2f2d384791cc89330d1ad713f40bdae421a2f321c768ebc2db8a3d) * radix256 +
          0x568da656e5a01b2e9b992066b8610e68c2b7938db6fae5ce924b7bbe9b943915) : ℤ),
    w3 :=
      -(((0x1246a3c08 * radix256 +
            0x88886a67b86956fe9ec9fee53e89db2cf016beb23096c83564d7d82857dba443) * radix256 +
          0xa6a65c4fe5bf23498f9603a21a5cf7e55da57c649fd8f17ecb7d37750c52270f) : ℤ),
    w4 :=
      -(((0x68290a88 * radix256 +
            0x7a1928ade72fd3a85e8eed672394962ceea361fe1840a918763b112a94945ea8) * radix256 +
          0xae04dc2765a644cc5af66293c5a35b66c640bf0945762b209aba2c504478d2b1) : ℤ),
    q :=
      (((0x3cee0c95 * radix256 +
           0x1818f326acae590466c33a9133354b52af5270cf64788e4c2ab689b09d1daba2) * radix256 +
         0xa0adec56fea96528c3dbb9acca95cfbdec106632000132101247b77b3b04be41) : ℤ),
    nUb := (0x154f411d9ce2efd97ef2ca3600a13fa000 : ℤ) },
  { k := 244, b := 685, Q := 703, N := 2,
    uLo :=
      0x800000000000000000000000000000000000000000000000000 * radix256 +
        0x3cfffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000000000000 * radix256 +
        0x3d000000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x2878a1135 * radix256 +
            0x450bb3a66855065cb8b423add3c7c08a7b782273dcd30feff49c5872d2dc49ae) * radix256 +
          0x9d240eceb85343196551a3fb799d1507aa420991b7ae8af74a0f48d39d47100c) : ℤ),
    w1 :=
      -(((0x40253571c * radix256 +
            0xdeaf8d33bf96ed37d055816434b8d23cad2098bde11dba6f7cf09271f44e11c8) * radix256 +
          0x1af7aaa69514670165f9a3938997694d3805a9ac656be056c693b651076a6f56) : ℤ),
    w2 :=
      -(((0x5df8a2d26 * radix256 +
            0x69262b285d464a119cd4f012db4bb8babd2b445e316b4d2e25da6fe5e1e6e958) * radix256 +
          0xefad86a8be0e4d9aa857632f7dfc74f4328d3045ba3224f64b7fbef35ae2e37a) : ℤ),
    w3 :=
      -(((0x719df6a04 * radix256 +
            0xe710893dff07a8dcc4c6c251084bb9c9b0a505fd86a6f1dcdc121648c6b99870) * radix256 +
          0x911a7b08c4bc3ead23aaab66cd591644ebaeb0b4bd6103ae86e1736e52e3efd9) : ℤ),
    w4 :=
      -(((0x2878a1135 * radix256 +
            0x450bb3a66855065cb8b423add3c7c08a7b782273dcd30feff49c3b4135a1173e) * radix256 +
          0x35a673f9f9e18e84a1df42f1dd5f1638f738b4ce897f96c7de27d0cf7bfc0c3a) : ℤ),
    q :=
      (((0x17ac945e7 * radix256 +
           0x99a3d98d5741e6db17a15db660f111b231a8764a044aaa7f886fc92a8efe658b) * radix256 +
         0x3010c557a4c29c572c4c44ffe3d5debb3b92a45b46bb2e8e326ab08531f2114f) : ℤ),
    nUb := (0x15ee5ae4cef4a58986872dc82d98000000 : ℤ) },
  { k := 245, b := 685, Q := 703, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000000000000000 * radix256 +
        0xf4ffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000000000000 * radix256 +
        0xf500000000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x5179a8dac * radix256 +
            0xbf07ce1920b73c0742f217423b69ad32f73a593833ce34810949fa33663a7438) * radix256 +
          0xd0db55b2fa2ddecfcd49aa4b212ce6bec6a62bbaf8eb616159d4ee6e9d3b6eb6) : ℤ),
    w1 :=
      -(((0x81229bb99 * radix256 +
            0x81fcac7fcda742fc10033b57f5c9ddfe028dcf58845b7b0b2461d566ebfc0a86) * radix256 +
          0x8962e938f06ae0c8444ea53a4a2df6babb1588847cba61c24cd78d4aabf0de4f) : ℤ),
    w2 :=
      -(((0xbd2dfc5ce * radix256 +
            0x25fbb62261c33bf0130b6906b6dee7f2d41d0627474d82bfa7d11834e5a9be7b) * radix256 +
          0xbaf5c8e0b55bca887569a0455e7a7ef06ab1f555fc3b65c1a43a88a09fe63a5a) : ℤ),
    w3 :=
      -(((0xe4bada726 * radix256 +
            0xe57b8a279752c8a38f711b17dc02507bf0bab8528ada096325cc5a26a97ed53f) * radix256 +
          0xf7b2a3f83c847ebee8aa844dcdde6618f91ea8fc7f13b0a7ce91fec9022ca4a2) : ℤ),
    w4 :=
      -(((0x5179a8dac * radix256 +
            0xbf07ce1920b73c0742f217423b69ad32f73a593833ce34810949dcd096bca86d) * radix256 +
          0xc57df54a7b58aadd1d60598d094e3ebe114049e64846d633efde518529c32481) : ℤ),
    q :=
      (((0x2fa8f2dec * radix256 +
           0xc2f4de66acf006f4cd112415ba6030cb0b537620508d468a1b33b632dfaac41b) * radix256 +
         0x290af69385ab9559e1842f20741050a7e7ad6e664a72ee4e1b8c37e67ac0cfee) : ℤ),
    nUb := (0x16916aa23fd57b9ba31478174574bd6000 : ℤ) },
  { k := 246, b := 685, Q := 703, N := 2,
    uLo :=
      0x200000000000000000000000000000000000000000000000000 * radix256 +
        0x3d7fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000000000000 * radix256 +
        0x3d80000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x3ce65ac69 * radix256 +
           0x9187fab8e399d7ebeac8499309c037ff4fccb630a93d1f9682797ff9df3c52b9) * radix256 +
         0x89fab53e8a90784a989e254230cb331742532b86bd50fbd663917a9b79330b3f) : ℤ),
    w1 :=
      (((0x6086209d7 * radix256 +
           0x591d9f2c93a61adb2170bce323a28e0a0061ad09831900b19a9615e33f8a5014) * radix256 +
         0x4960fe3cb241a1bed7bef2ed5307af39688020ecdd93efb3d8ed5d84bbef25e1) : ℤ),
    w2 :=
      (((0x8d67aeadb * radix256 +
           0xb3bda2e5f8ae17a71e975b77c6cbd0b3881bd2746ddf7988df0af1053b198c91) * radix256 +
         0x60ae2536fbb3128f48fac76aa623fab6c855b1c46683b069bf6d4497c2317a9a) : ℤ),
    w3 :=
      (((0xaaf7a8a0c * radix256 +
           0xe74a08c9e2682524c7572fc796f4bcbbf1aefb2414d906cf270c6af84d26461) * radix256 +
         0x71e3e2c469cbc6690c2c0fba29c65e0f05a6671c141926dab4653f3a4865b91a) : ℤ),
    w4 :=
      (((0x3ce65ac69 * radix256 +
           0x9187fab8e399d7ebeac8499309c037ff4fccb630a93d1f96827974fe5b29d5d0) * radix256 +
         0x860d5bbb3cd9742e6672c49287622f2be70844c51a08e7c47cba510f9e67dff1) : ℤ),
    q :=
      -(((0x239fc5d6d * radix256 +
            0xc795a473b00c42ef36a8735019e2560ab094f6d8d9dbe11b182709fa15e6e1cf) * radix256 +
          0x7c507c4dcae412f555152a3361dbe1d16077ee5fdfde0e4706c29ca5cf398a9e) : ℤ),
    nUb := (0x17388548cc55788b037d0cc6a870500000 : ℤ) },
  { k := 247, b := 685, Q := 703, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000000000000000 * radix256 +
        0xf6fffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000000000000 * radix256 +
        0xf70000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x114044289 * radix256 +
           0x4dc1dc1798ab6fac1729ce991711847431686d0821a18e44ea06822302d2677b) * radix256 +
         0x623cf6eb05f383956f5e53765c3333b7a7a052651f8862f833f521b8d3453d56) : ℤ),
    w1 :=
      (((0x1b579dcbc * radix256 +
           0x123a4014ff0c865ad68229d572ad6eacf3c861bc68de992888469561586dd861) * radix256 +
         0x2ab2dc8acfee658db07e4e71bd7059b78550e8090f714387a6fd18315aa7875d) : ℤ),
    w2 :=
      (((0x280e40aec * radix256 +
           0x84874080809e5404d195a50d79dd3e7f3b56534eec04d353eca48e2b1225762e) * radix256 +
         0x790bdc0d20a7a485448391f8c60bd35da2c3171709dce0603e11cb87cb70ef86) : ℤ),
    w3 :=
      (((0x306e06dae * radix256 +
           0x99ac973f91deff2077ee6a4e1ac6b40dfdaf8c35357e3626bbdfbc2abeaeab93) * radix256 +
         0x493511ddf3abdee0ce687b6d0cf863ff68e9a3a531741b4101bad78e35a07fc6) : ℤ),
    w4 :=
      (((0x114044289 * radix256 +
           0x4dc1dc1798ab6fac1729ce991711847431686d0821a18e44ea068094cd9d8696) * radix256 +
         0xa10196f247d538857a113edb6f57932d56dc734ce8011039e48b9d755269f7ca) : ℤ),
    q :=
      -(((0xa1759a32 * radix256 +
            0xc47863fd666116aebf585b3c5b9bea38c25ff4b4473d0ae39e418fd284cfb631) * radix256 +
          0x208a495ad2ee9f38b220570c6b2494dbb8e3cd73ac934a72bd4da34949d67a68) : ℤ),
    nUb := (0x17e3c02397914e5a1ab6c40cfb830e2000 : ℤ) },
  { k := 248, b := 685, Q := 703, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000000000000000 * radix256 +
        0x3dfffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000000000 * radix256 +
        0x3e0000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x36cd3264 * radix256 +
           0x290df5e78c18858ee5f370556b8851dd88122c7adb083ec438ea61f7987aa4a0) * radix256 +
         0x9b8e9831d97bcdeb4cf440893bab1fc9a18b88e1baf8d2691d8bac87e83aee0a) : ℤ),
    w1 :=
      (((0x56dbc03b * radix256 +
           0x80c961f102a3e045b52d0a80068cf5ddf4ad1f25bec6a5c4f79ff5fb5c7785e1) * radix256 +
         0x507406fdd87577d83249d42e9ef8268d61b6d16a50fbb957b9988d249053bbcf) : ℤ),
    w2 :=
      (((0x7f3ec94a * radix256 +
           0x8686c797ba01d44fdec04f958600c6a0f41f19f03b3afe754bdf7639568a3805) * radix256 +
         0x572cbd737aa7697c8b66b6fdbb07bbe5136453b0e8c0503b6ba16ec4cde9d093) : ℤ),
    w3 :=
      (((0x99d8ef4f * radix256 +
           0x4a0b4ef2d303af5c222b4ad17f5ba1575d952b86847ea61c4def1654345e6bb1) * radix256 +
         0xee91fe01e84d40ce53f3703404da757b609608941a1b7fdbfa4850908107dab2) : ℤ),
    w4 :=
      (((0x36cd3264 * radix256 +
           0x290df5e78c18858ee5f370556b8851dd88122c7adb083ec438ea61d0108d7f07) * radix256 +
         0x653cff98d041b7ee071a02668dd20ee6a4057faf3cedb97c2e44c622ad1165d0) : ℤ),
    q :=
      -(((0x200e8dd7 * radix256 +
            0x57bb6c09768b5ab6cf399a2a9b04a4006c9af2aae3be6700beb5b9f3348ff5f2) * radix256 +
          0x7fdd89a7d9b76ea44319deece29ae5ed0a761bfcdffe7cf843bbc7edc40fa25d) : ℤ),
    nUb := (0x189330d720c9d82c4ab5995f6400000000 : ℤ) },
  { k := 249, b := 685, Q := 703, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000000000000 * radix256 +
        0xf8ffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000000000 * radix256 +
        0xf9000000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x38d641218 * radix256 +
           0xec49b0d102434af7d98203c34c140896b052e1154451464c3794bd4255414353) * radix256 +
         0xfa742e1e9530043dade55e179d50b2003287d47bb54673497b3021d579a402fa) : ℤ),
    w1 :=
      (((0x5a159b8d9 * radix256 +
           0x243b8cb7bd6dc79406b8c9fa9ce8deec8524fffb62fb0924defa72e740c7492d) * radix256 +
         0xaf5be6427b706a67bc0424c02656f71929f7757a4270ee98e50a40941753c082) : ℤ),
    w2 :=
      (((0x83f8a4ff5 * radix256 +
           0xe402d1a051504bd8025b6cf2ba2283d335af922daed219e31cc0e9e31e74af26) * radix256 +
         0xf4bb1cc4d4a3352f199f23ea5443f48079a2e7b81fbabfaf2943f922c8565133) : ℤ),
    w3 :=
      (((0x9f8fba75b * radix256 +
           0x244e9f332ab5ae12f56bc20a62388dcbefac0ec3f79752941649f97c73b080d5) * radix256 +
         0x86a17857b1b8137df516c67503172602d74ddad63c4e0d2602eddf11b4ad5773) : ℤ),
    w4 :=
      (((0x38d641218 * radix256 +
           0xec49b0d102434af7d98203c34c140896b052e1154451464c3794bbfa56ef73de) * radix256 +
         0x9db11e3912ad192a82d0334ee6239e0c07d3e4bfb99db7c0b696530b98a76efc) : ℤ),
    q :=
      -(((0x213f5a6c0 * radix256 +
            0x37f1dbe6bb2a7c9c2d36c63750d4d655d4d21ee61ea9c2d8a766f1adf7af4044) * radix256 +
          0x6b85b3f2fc6591f7912eaab908757f0772254a1fb3bf2dc254fe814c86ab3519) : ℤ),
    nUb := (0x1946ed625b80382b30e44e209e3ecfe000 : ℤ) },
  { k := 250, b := 685, Q := 703, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000000000000000 * radix256 +
        0x3e7fffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000000000 * radix256 +
        0x3e800000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x7fc5a43d9 * radix256 +
           0x61dacfe963e5c24162e3d7ec5e30d615472e5b2af40188497a8cc0054e6011bb) * radix256 +
         0x6ac4cbe36a831fbad21f8776d14502abcfa7ef05043e26fb78c9f309faebd06d) : ℤ),
    w1 :=
      (((0xca838e27a * radix256 +
           0xf36d685b7d5778b307f59fdd4d95312dfc5cdbea3a607582e1201ed762557f) * radix256 +
         0x60abaf06f1c33535f3b111dece8c64d02b7e5415292ad50c348d007a01c37743) : ℤ),
    w2 :=
      (((0x128ad6f8b8 * radix256 +
           0x861d80cf29e072c59e54ca6c1fe3d732b074ced93dc54ded2ed8462d41e894ed) * radix256 +
         0xce2c39288d9098a4bfb930a230bb9f075349169322f458cbfd4971257caa96d8) : ℤ),
    w3 :=
      (((0x166b392c03 * radix256 +
           0x77eb14e27a89805e7bcf9d978f6b7541fe64f73b20fdaba346e5136883e6fde6) * radix256 +
         0xed68b3255b87ea91f200025fbb3467e2331769ccf9564af7aa671d3f0b7afd95) : ℤ),
    w4 :=
      (((0x7fc5a43d9 * radix256 +
           0x61dacfe963e5c24162e3d7ec5e30d615472e5b2af40188497a8cbe94a24cc7a2) * radix256 +
         0x5ccf096108eb89b3d0923a550b2f344d48624d0a1eb96712dc6c29bfa61fe08f) : ℤ),
    q :=
      -(((0x4abde9ea0 * radix256 +
            0x9f189d7ef797953750241db37f1cbf1be6ce01b0f638d82c0855c4c557ab9e01) * radix256 +
          0x21febb469c3c3a424c9a7ebf4b0ab397e4dec4cadbafacc56de3e5858ffc3185) : ℤ),
    nUb := (0x19ff0c1fc9d8f1f229a340ccaa7f300000 : ℤ) },
  { k := 251, b := 685, Q := 703, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000000000000 * radix256 +
        0xfafffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000000000 * radix256 +
        0xfb00000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x7724c4aae * radix256 +
           0x4056a4b516fd0240666e086c942516f9ccec13757202a7b71ad71b94654cf29d) * radix256 +
         0xad9b73da01b7a1c29c1c3ee206ab11d8de60843a837f19fd3f4793be73f5b3e6) : ℤ),
    w1 :=
      (((0xbcd692ea9 * radix256 +
           0x3459f1cd4c79b354692c02643de8769f8abae6479e0d88487daeacf6c66ef743) * radix256 +
         0x91d22291feb00f578a9e545f6e8894123293f75b050966c219d64ced0fdc3eeb) : ℤ),
    w2 :=
      (((0x114a497367 * radix256 +
           0x82d22da53e2a4d3a010fd02c43363131b028190bb1f9723babff3b60e294eb5f) * radix256 +
         0xe1068d8b8b26b429f90e660b700d4ba837a3e48e5c9203d6840f1279016ffc68) : ℤ),
    w3 :=
      (((0x14e7a7b58d * radix256 +
           0x620af0cfd9a6b5b30efcadf9691e079911fda78e1c68179f07e2240fdbe0116c) * radix256 +
         0x6f398c4c2c9db25a3879eb8cc7fd2b6881b21a15ef38b8e25e95a8291c9c1f35) : ℤ),
    w4 :=
      (((0x7724c4aae * radix256 +
           0x4056a4b516fd0240666e086c942516f9ccec13757202a7b71ad71ae881fe5650) * radix256 +
         0xc8819503c44bcd5bf854685b5e73ef205e8e92dd6980c6f25dd899a2a5376964) : ℤ),
    q :=
      -(((0x45b1ce3fa * radix256 +
            0xf4034d18357cb11402bdf9f7a9c35fa5bdced2d22c0ae09162d838592cd32cac) * radix256 +
          0x6e027827a660be9d5a9f219f78169170277690e516944c012edf765a3dddc0be) : ℤ),
    nUb := (0x1abba3c699485dbaa045b919cb3070a000 : ℤ) },
  { k := 252, b := 685, Q := 703, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000000000000000 * radix256 +
        0x3efffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000000000 * radix256 +
        0x3f00000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x1890ea60d * radix256 +
           0x149b89c0122e46bf804e56ffee5dc64adcab55bd004fa4c0654f641684800d01) * radix256 +
         0x3a841f677d65ead63cf60c5b29174ad1d68023118f8d28483a6097bfcb3247f4) : ℤ),
    w1 :=
      (((0x26efb1ff3 * radix256 +
           0xbf3491df00f7ef6ccb7816737322db44318b527372e32a9de6711343dad5c1a1) * radix256 +
         0x1b5ded7511e6d73b8f842fb0d9b934a356db059596e611670e49929ffd95d689) : ℤ),
    w2 :=
      (((0x390a68e0a * radix256 +
           0xcf507678a5dd2982680169ed166b935a114c5b4f3e8973bd8a2a45b6cc071696) * radix256 +
         0x5ee883f567840b6145495181cce42c4a9b0035e185e588d6d5d2f2481567b1e) : ℤ),
    w3 :=
      (((0x44f737ce8 * radix256 +
           0x71ad0f9c2b57e13eb852afdfe0a18abb50d7b5a3c3464b418e5ff273b6258acc) * radix256 +
         0x10939377f212f52944160f14e64d0e435c6373ba0877c7f5a3ff4145db4086e8) : ℤ),
    w4 :=
      (((0x1890ea60d * radix256 +
           0x149b89c0122e46bf804e56ffee5dc64adcab55bd004fa4c0654f6404cc01ae68) * radix256 +
         0x72526372f12b9971eeb56ef522541ad10a64a923bd6361fd55f537cfcab1d5ee) : ℤ),
    q :=
      -(((0xe5ec79e6 * radix256 +
            0xaa99081eeec9a8ad4b29bf7384c514f954dffcb6729385dd8121c0759993f64b) * radix256 +
          0x1eb01c37ac0ba28da3924f2b9e530fede47c2173fe16a17e43907fb6ffe5f7ae) : ℤ),
    nUb := (0x1b7ccb6bc18ad083c105e9878fc8000000 : ℤ) },
  { k := 253, b := 685, Q := 703, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000000000000 * radix256 +
        0xfcffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000000 * radix256 +
        0xfd0000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x3e8c77956 * radix256 +
           0x2ff700e01298e7d61721be598265210cc005c86f4e929ce52f0846f7383062b1) * radix256 +
         0xac801f0875d006b7f174a3f156ff3fe2e70d653972f168810f33acc0d3b644a5) : ℤ),
    w1 :=
      (((0x632328f17 * radix256 +
           0x49c4bf9b0f2bd65204c43a1f795464cc8fc33824c340f54267ec30b23d6e0389) * radix256 +
         0x3c1498dc6b33e9dfa9ccad8da8855a7ac3e12288bed9ff68386489c6ef6724b1) : ℤ),
    w2 :=
      (((0x913bcc1aa * radix256 +
           0x9ae009954cc554c14765a382ed2383bc1ce03f8f72d9ac9b60f2e8fb81507b25) * radix256 +
         0x2608c421c216c440a23861f3dd070649137a79c235c04193f1eb5c1607f06de2) : ℤ),
    w3 :=
      (((0xaf98adab2 * radix256 +
           0x3afb02ed8d2acdbe7199df9af7badb414ca09a0093a2ab43c1d758eb6b98e649) * radix256 +
         0xe0eb7e159cf87842fd9fd2f080106e6a28b803d906412733d15156fb939c40b7) : ℤ),
    w4 :=
      (((0x3e8c77956 * radix256 +
           0x2ff700e01298e7d61721be598265210cc005c86f4e929ce52f0846e0a8e98b10) * radix256 +
         0x376075efe41e256907c2790e2c1e0c4b6192f82d865b6a56bbba612a53958894) : ℤ),
    q :=
      -(((0x2496b15c1 * radix256 +
            0x19cdbebafc92ee7beda27bc5f6ef43bfcfbd6fb574ae585d38e3ffd1fa9b6eef) * radix256 +
          0x93ea0c8d48e5d5c1e1775d60f8b3499fe4b3d8fc497175ae3acc734e3de210da) : ℤ),
    nUb := (0x1c429a8325ead5702267e6d4a7518e6000 : ℤ) },
  { k := 254, b := 685, Q := 703, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000000000000 * radix256 +
        0x3f7fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000000000 * radix256 +
        0x3f8000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x18ed33d90 * radix256 +
           0xe2beb57a2bc4139242684e7c4303625c8bc4606f7a11ebbdeb84477277577ff1) * radix256 +
         0x70795855def6464a084611028e865489a0bb59fce83db0a814d8b83d5037d527) : ℤ),
    w1 :=
      (((0x2781f77b0 * radix256 +
           0x2d0285a8d731483d484e17ea005052f0cfb268164e512a08c65fb317f695e0bc) * radix256 +
         0xd6888b8c4899caba628f09141052c4cb12f151d8f6583d96113d2e38335d6a05) : ℤ),
    w2 :=
      (((0x39e0b184f * radix256 +
           0xa21eb1f8a972ab54ca4a7748fcf89fd825c5e55c67040229e3d9705735c249dd) * radix256 +
         0xadfb345a8303ae8f5a991e9834cf51888a825fd312ffbcf26ee829417bc15cb) : ℤ),
    w3 :=
      (((0x45fa4ce2a * radix256 +
           0x588530b481824fd246f1a8941298690d7afde5ccd2b0929c1210158082cce145) * radix256 +
         0xbfac8d41fa13b15f1f04aaa01614ba0bbb21ea78bb774a0545622b7ebd2a377d) : ℤ),
    w4 :=
      (((0x18ed33d90 * radix256 +
           0xe2beb57a2bc4139242684e7c4303625c8bc4606f7a11ebbdeb84476df8935d28) * radix256 +
         0xe1c0e99701b7fb4523f01176e9dd9cf4622f5ac49904afc1883063215ce1338d) : ℤ),
    q :=
      -(((0xe94c3a1f * radix256 +
            0x4a43d02eab6d34ab05e5c96dbd4cf09443ee07a6d43f3e4adadb7010c8b9e7f5) * radix256 +
          0x95ebcd893e09994d2d3db03b65394a3ef2bde3745246f93988f3d104791b4a0) : ℤ),
    nUb := (0x1d0d28e0b8d7d493fb83d5d435e3900000 : ℤ) },
  { k := 255, b := 685, Q := 703, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000000000000 * radix256 +
        0xfefffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000000 * radix256 +
        0xff000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5049dc8fd * radix256 +
           0xcd97c25b9623b4166c456764ceb6a7d1b5977ae5889e657a24c1e6f597968ab9) * radix256 +
         0x1085b7df010b1659164c041a5fa5c1d82babcc93a1f4330b051ea213f4f58750) : ℤ),
    w1 :=
      (((0x7f41198eb * radix256 +
           0x41e20837ec942ab84067e50e48b22d0de394bd2275d63808f2f6615ec432e387) * radix256 +
         0x18dbb81538ca5bba3748786e1d98ea581396a99a8d954e5039a6d1aca83a4e9d) : ℤ),
    w2 :=
      (((0xba6c96b0f * radix256 +
           0xe4db51cafbc38d661e5feabe7f367f2a6e44ca526fbe44d648fc7a5886a294d5) * radix256 +
         0xfdd7a5b8df55d1992cc0e02ace8814b3468f14935ceb6f7fd5e4a869097c251e) : ℤ),
    w3 :=
      (((0xe165fc04a * radix256 +
           0xc5cda6c339b2e1aba802357a142957c988279a95d3156da6975d8add558d362a) * radix256 +
         0xa39c0c7db9672aab807360728ed635d0c0427f6b6b590b988158de0d0f65d451) : ℤ),
    w4 :=
      (((0x5049dc8fd * radix256 +
           0xcd97c25b9623b4166c456764ceb6a7d1b5977ae5889e657a24c1e6ee5a47467d) * radix256 +
         0x76757808d073482e04e4d5da3e3e79d136899d835be64914de8ceeb6ddb0f9f1) : ℤ),
    q :=
      -(((0x2ef73cfed * radix256 +
            0x744a45dc567076a1d4227da979fb853c2dfd423ced37d28ece34818e5a2db0f6) * radix256 +
          0xc1b5019cd83e168da37d6f9f608d94b32e52a5c1655cb03745aed1cf20ec003b) : ℤ),
    nUb := (0x1ddc8eb9a1cf836e7caf901b6822d72000 : ℤ) },
  { k := 256, b := 690, Q := 708, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000000000000 * radix256 +
        0x7fffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000000000 * radix256 +
        0x800000000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x6cbf51577 * radix256 +
            0x1fcd765d861e63649ea0a24169ad3716467da61db5524a2e2fa7eaeb987919b5) * radix256 +
          0x4e420fea5c989898818438a14bbecb721a7814bcc0fc66a0196a1aeb859a7874) : ℤ),
    w1 :=
      -(((0xac5c46506 * radix256 +
            0x8c132bd297291f992b8e4a01aac934b3faa39c5995ae616922eda89bd48bc78f) * radix256 +
          0x7fe5bc2e8e6a046f2e278bdb9190d37d18131af6c1783209da8b7511cd9c0684) : ℤ),
    w2 :=
      -(((0xfc80e4dd7 * radix256 +
            0x73de0247ea4b776dfa02a09f6cabf48952848cb42d32491835477fd8a381bb59) * radix256 +
          0xab6431a27d5fa2afc05cf0823e24985bcdd048b30a0eb44e7b0a0bfd192ec819) : ℤ),
    w3 :=
      -(((0x1314ad87ed * radix256 +
            0xb6117123d5a74df760ec90ceb50415e7c361684df1ae84afbbdcd91fd9cbb13b) * radix256 +
          0xd48008f35d2b686b755b9186a385183142bf31d9b2dc7e6353e84af2fae8500d) : ℤ),
    w4 :=
      -(((0x6cbf51577 * radix256 +
            0x1fcd765d861e63649ea0a24169ad3716467da61db5524a2e2fa7eae6b15bef6c) * radix256 +
          0xd62995108ba3e83031fa0605c81438b34e21dc4e50ef31fd830155bfd9db1458) : ℤ),
    q :=
      (((0x3f9cf4f8f * radix256 +
           0x6c45b575110abc348ceda7c0411bfd9db425f63be05c173af345c28be8a393a9) * radix256 +
         0x31e5676e3ef18ddd7d3e23531281706f770a4653083c4884caf34a14ded58171) : ℤ),
    nUb := (0x2026f8343e8c37ce86fc38000000000000 : ℤ) },
  { k := 257, b := 690, Q := 708, N := 2,
    uLo :=
      0x8000000000000000000000000000000000000000000000000 * radix256 +
        0x201fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000000000000000000000000000000000 * radix256 +
        0x202000000000000000000000000000000000000000000000003,
    w0 :=
      (((0xec734ae8f * radix256 +
           0xf44980495c8d46f22a71d5cc125f53a4c5aa6c19e100bd86ea208af51d439dd6) * radix256 +
         0x66ebf9a26f102656b2495876ff09f32e92142f5332c44c577a61a16fb8498e69) : ℤ),
    w1 :=
      (((0x176c3d4340 * radix256 +
           0xe797fd65f19b115644bc5f65883c31fb4bd18ee6bd2458ff8690823c822db5d7) * radix256 +
         0x9f0f1015cc2e1d6e5842f94469ee1090c6da45a622572efd596d3c524fc8e5) : ℤ),
    w2 :=
      (((0x225054f174 * radix256 +
           0x84c925e24349f2a8cfb102fe60477bfcc5987e099559d60a2bbc89cfd2fff6a9) * radix256 +
         0x2028c2469e8c7169d8855ede9299b6f6da646ea19133cb801e8eb704d11e909a) : ℤ),
    w3 :=
      (((0x297ccd2803 * radix256 +
           0x7f9cf11765c3969fcfcaadf77cc8e6657c6bb20ba29e58b6503466085d73f465) * radix256 +
         0x2d6958f205ef82a1ff0c4dc441fe23e144c9f177782987f4b3f6f525ce04ed52) : ℤ),
    w4 :=
      (((0xec734ae8f * radix256 +
           0xf44980495c8d46f22a71d5cc125f53a4c5aa6c19e100bd86ea208aefc8c2d576) * radix256 +
         0x870384eb487f1371c16c8f43ad088ba316eb54627ecd8ae4c03060a69b85fbd9) : ℤ),
    q :=
      -(((0x8a50894b0 * radix256 +
            0xf34e7d1c950dca641a4a899975dcde56862722ccdc239b789c6ffc94ca5c1760) * radix256 +
          0xacf1dba00462d38657b1bc3a841afc4dd8ac77bacf81264e114ceb175f723852) : ℤ),
    nUb := (0x210ab099c4725614b2f278918c13d80485 : ℤ) },
  { k := 258, b := 690, Q := 708, N := 2,
    uLo :=
      0x4000000000000000000000000000000000000000000000000 * radix256 +
        0x80fffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000000000000000000000000000000000 * radix256 +
        0x81000000000000000000000000000000000000000000000003,
    w0 :=
      (((0x4f3991196 * radix256 +
           0xca9f3c595568182207f89e124edaf36b82330a2bbe54a17e9edfb7d40981f171) * radix256 +
         0xaa76411666a740684f16ef2347736d3f6c6dfe61f47939faa98fa76838a55df9) : ℤ),
    w1 :=
      (((0x7d9185d7d * radix256 +
           0x678172cd8a39ad7ec9a5e902acaa894d1bc0d10a53f39108040dff467cc73aec) * radix256 +
         0x69c7992dda220ec18b1c963a8d977689597466bbb942e8f266febfb24fa6091d) : ℤ),
    w2 :=
      (((0xb7f456f9b * radix256 +
           0x5e2af530bb884defe9827532036fadc71a49c57622398f2b58953b9165c0a4b7) * radix256 +
         0xb3720605de5cd75bd2ef0ced7c8cd8b143876738d167fd36eae428e54c6450b0) : ℤ),
    w3 :=
      (((0xde698e6e0 * radix256 +
           0xcc4d6cf61b4188dfaaf396e6719cad1b0de04e503f4f3d06a1d9f8a84ee55cc7) * radix256 +
         0x2a6ab8b5f498442261a38ade48441f8b5bffb8839ce30a766a69c794e3f7044b) : ℤ),
    w4 :=
      (((0x4f3991196 * radix256 +
           0xca9f3c595568182207f89e124edaf36b82330a2bbe54a17e9edfb7d324e9b622) * radix256 +
         0xe1e039139159a5244f7ee66bda93c4dbcae910ded0c4e4a91fa778ad3e6ada5a) : ℤ),
    q :=
      -(((0x2e57f4be6 * radix256 +
            0x9ce2367434d1955cc1ad4af05dcf95e1998dc6de959eef89652e4856bf4dd9d3) * radix256 +
          0xbd27584124a6de977edbb0f1ac2c8a1f917246fc6d38396677a5d241ceda1261) : ℤ),
    nUb := (0x21f3ca01d4731f5f4d9dec636ca40fe01c : ℤ) },
  { k := 259, b := 690, Q := 708, N := 2,
    uLo :=
      0x2000000000000000000000000000000000000000000000000 * radix256 +
        0x205ffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000000000000000000000000000000000 * radix256 +
        0x20600000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5f0d86e91f * radix256 +
           0xb4c642857ffb6746c5cdb92f8b79b40a51f6782e33be02fd909b42685925d996) * radix256 +
         0x48bd86e97d52458ec984e14203f189331f216d9afb8278dcb71bc07bd97c4622) : ℤ),
    w1 :=
      (((0x96a7ba50e5 * radix256 +
           0x39674d1a6989b2d00ef6407d6261573d8a7e726b4e5d51837efe6f01a39b5eed) * radix256 +
         0x4e229032896beb11758df62bed22e95dc9708492994336f3d8a7cf14e3ba441e) : ℤ),
    w2 :=
      (((0xdcb4b331ab * radix256 +
           0xb5c6617989804c3ecb13e3cce3552c5a3d06bf17040e5d0c7dc3c2d4723f5b28) * radix256 +
         0x549532290b93f560a4c48d319579a33bb2dfacbf47165af70fd6f6e90e1a8fc2) : ℤ),
    w3 :=
      (((0x10ad8d8c68b * radix256 +
           0x8cc1c3526c70a455324c1c7fa5130c1dfd895c1a197b387cb60a2ddc6143df70) * radix256 +
         0xbabdc29b9554cca2303f6a1980a27230e8e78ea24075b7dfc194ee5480ac24e0) : ℤ),
    w4 :=
      (((0x5f0d86e91f * radix256 +
           0xb4c642857ffb6746c5cdb92f8b79b40a51f6782e33be02fd909b425fc7081c42) * radix256 +
         0x671b3e39766cb602a630fe2532be662ce1fe60a1f552fb287728425b3449aa61) : ℤ),
    q :=
      -(((0x379a3367c5 * radix256 +
            0x84a10a94e98e4b894928874dd6e7a3333887fa3d1a9f4e85ee6335311ef15770) * radix256 +
          0x936f3f1aa0ece6ae177973ce52767dc14b736df926b370cf3facc9c773ecd8c1) : ℤ),
    nUb := (0x22e25f6c3372346fdef62109612be114fb : ℤ) },
  { k := 260, b := 690, Q := 708, N := 2,
    uLo :=
      0x1000000000000000000000000000000000000000000000000 * radix256 +
        0x81ffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000000000000000000000000000000000 * radix256 +
        0x8200000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x12b7e0b57d * radix256 +
            0xcd56f95f93091d07101cac0db05f8bbba82156e3938348cad3787c7cbcde87c8) * radix256 +
          0xd6c281b3666c7ed2b352c8a6a76568606d1839da5be110eade60a5e0c5bcc8fa) : ℤ),
    w1 :=
      -(((0x1daaf25292 * radix256 +
            0x51a4bc0a407c94591026b0a644abaa5bef166b37b9f06dd186b33fe53f9434fe) * radix256 +
          0x1c136c4a6d35823038d00130bf07c6f1085d1ec18892f375db999b52536fbb7e) : ℤ),
    w2 :=
      -(((0x2b76654758 * radix256 +
            0x6e39c964000b2db1e9e07867e16951fa4b9f75a962b73c76b40c678165717492) * radix256 +
          0x5f23c3414e39595dbdbe62219f0b75641d05e6ef0a9d894ee78f21fe4c6ae214) : ℤ),
    w3 :=
      -(((0x348c806b96 * radix256 +
            0x5d475a1e9409b87b3e42ce66032c43298e8eefde0f690c89ba3bd5caa2e8d7a5) * radix256 +
          0x78ddbb959dfb97f887cf63724e3a9267a788c8ce6420a05bc526370de5c2a64f) : ℤ),
    w4 :=
      -(((0x12b7e0b57d * radix256 +
            0xcd56f95f93091d07101cac0db05f8bbba82156e3938348cad3787c7be4d4c8b7) * radix256 +
          0xb82614c38bf6d2d58ce0f069f0a532419166b99636a3b986daccae64122f6e25) : ℤ),
    q :=
      (((0xaf3119d14 * radix256 +
           0x844dc2aaad737752000a0498944c1ea046f51454266d2506b33ac441f484fcc5) * radix256 +
         0xbf6d3aabe88e747f37688850b318d79fbaecfed352c4d83541d1bcc909ec8388) : ℤ),
    nUb := (0x23d68c44a4907543df309df97f1a778e00 : ℤ) },
  { k := 261, b := 690, Q := 708, N := 2,
    uLo :=
      0x800000000000000000000000000000000000000000000000 * radix256 +
        0x209fffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000000000000000000000000000000 * radix256 +
        0x20a0000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x1fbbec2284 * radix256 +
            0x1b7a2b9e4220274337620711772dfa65e2455264ca108875febc1b8174bfcf02) * radix256 +
          0x8c7cdd383bb6becfeaf9ccbac97bca52e976f240b30222aff3406645fd1965d7) : ℤ),
    w1 :=
      -(((0x324c1cc3fa * radix256 +
            0xed7a69f611ffffcab367d460d576e51782fd71173a27de1bcced65863d3d2107) * radix256 +
          0x238dc1b81ca3a432e388fe73c29696ee36f42cbef787742d3dacb4c188d9fff7) : ℤ),
    w2 :=
      -(((0x49af29e5f5 * radix256 +
            0x3a755aa52e28275a49830d02efab037dc8dca89ca8a69c09896d07cc3e235e97) * radix256 +
          0x20cf2778cea39980d892deb040f9d40d57e4d8855b8aa07c713ca4d9770698c1) : ℤ),
    w3 :=
      -(((0x5916bbc953 * radix256 +
            0x9f21a2681d07ecf14783868d5f363e87d360f0d2ebeab91cc8a7e2641291dfde) * radix256 +
          0x7c10c19258534d072bf873d93cf93c105febf567cd840831aca2a57e8f97f1aa) : ℤ),
    w4 :=
      -(((0x1fbbec2284 * radix256 +
            0x1b7a2b9e4220274337620711772dfa65e2455264ca108875febc1b80bd9e703a) * radix256 +
          0x1e06d847eacd6febeaa4cd6a107173af91473f230b6d6243f5c023458899b273) : ℤ),
    q :=
      (((0x129030a176 * radix256 +
           0xd2003e57cfdfd8877c05cd4f5e48eab1a0b81eb2701755a5ce314abdd2351734) * radix256 +
         0x33a5e1fc4ca9f118a3c6809e9b8d01a71304e074ed7d13f0195aadc4be7b6c53) : ℤ),
    nUb := (0x24d06c642be2585caa4037f1bdeae12ad6 : ℤ) },
  { k := 262, b := 690, Q := 708, N := 2,
    uLo :=
      0x400000000000000000000000000000000000000000000000 * radix256 +
        0x82fffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000000000000000000000000000000 * radix256 +
        0x830000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x6a1e676d18 * radix256 +
            0x5fb7ca9651583ac3ddad5af76ed29b7a52b0b4aebd5e60a5cd0a48660622f7b6) * radix256 +
          0xa035c81dddfcee1805d00e4c81ee6fb6ba326f45264556625902c6db5509146b) : ℤ),
    w1 :=
      -(((0xa831bb4c49 * radix256 +
            0xc8e5c1d968237ad35ce07d60158b3d3b049063af8a5dabda0ce97743cfb04bc) * radix256 +
          0xdb5d51c8b406b6a9c23f5559b929e9cb2b959bef3d7906e4be3416cb039b58bb) : ℤ),
    w2 :=
      -(((0xf6666fcbd8 * radix256 +
            0x84cf7708f735948ed4e0fb36b45d3aeae6bb932608115233c094b350d112e23f) * radix256 +
          0x341d6c3be904e470fca2b454586c9177a6636d021ce39281b8c0ea25f5e9c97c) : ℤ),
    w3 :=
      -(((0x129e9bcee11 * radix256 +
            0x355cceb0ac9def0654e6d407206e6f43ecf8b4eb30b4a656d5ba05c8533cc659) * radix256 +
          0x8fdcc450f8da48a59427680ba948fe95144bc6a7fe5925f756e60b848ea310b4) : ℤ),
    w4 :=
      -(((0x6a1e676d18 * radix256 +
            0x5fb7ca9651583ac3ddad5af76ed29b7a52b0b4aebd5e60a5cd0a4864d3f14b81) * radix256 +
          0xa4d39e581219dd8db9510b31b15a4d13bc7e500927823219c8dd6a3f4f5b3cca) : ℤ),
    q :=
      (((0x3e1353df30 * radix256 +
           0xacd691874529fce95820acde928618595d98518c3b477a17d3c45044cb3a6419) * radix256 +
         0x370e934bfa058f83fe996d401d7d46bd1d16db2f8078d371f06c40c8b4139c74) : ℤ),
    nUb := (0x25d01c1253a6ac3b9b717b21d553876b34 : ℤ) },
  { k := 263, b := 690, Q := 708, N := 2,
    uLo :=
      0x200000000000000000000000000000000000000000000000 * radix256 +
        0x20dffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000000000000000000000000000000 * radix256 +
        0x20e000000000000000000000000000000000000000000003,
    w0 :=
      -(((0x9c433a541 * radix256 +
            0x5c1958977442a986918715152df3b18c44e942c043193825516fb15216eef7ba) * radix256 +
          0x2c4e92a7a77c9bfef8dc9e074be477120ebabccd300c33e7886e707bea2ba126) : ℤ),
    w1 :=
      -(((0xf7ab9db4f * radix256 +
            0xe18f6dd38e5e1b9d4f34ecb20d8cf21439ffc591a71fa13e9f76efd2df05b24e) * radix256 +
          0x41162d64d21237e479c47f9f391bee510761ee8530505811c7dc8424cb9d0baf) : ℤ),
    w2 :=
      -(((0x16ad49e5de * radix256 +
            0xd949d81f237af4a8b50ed2e94a12684f98fb53d5ea7001813697c6fd89209c17) * radix256 +
          0x65b38daa686bd965d3cf9998c66714669529bcfb6332d122d0f567b47642098) : ℤ),
    w3 :=
      -(((0x1b6af4232f * radix256 +
            0xa3c3441e33071bb0cbe97de7b73b9a6a34ea2ce89a0b911c06cbd38140b67454) * radix256 +
          0xd74b4970cd29fb17a06ff2f24cd3467a06557e6adb9d82d389cdcd01c389eff6) : ℤ),
    w4 :=
      -(((0x9c433a541 * radix256 +
            0x5c1958977442a986918715152df3b18c44e942c043193825516fb15208d7f064) * radix256 +
          0x6f31d018fe3e85cb3ace9d725fd7cd7cb331fa27c6483d1b421268519fb73eb0) : ℤ),
    q :=
      (((0x5b686360e * radix256 +
           0x8576153c1a1b7216bdadd79cdf994087f51682d1640669194e073e8f20dedd36) * radix256 +
         0xa41060002922e1ea5b29ce904771795381e80e25b1cd7029e3ce64157d475a1d) : ℤ),
    nUb := (0x26d5b80674003c1187a8bb81f83f34bee3 : ℤ) },
  { k := 264, b := 690, Q := 708, N := 2,
    uLo :=
      0x100000000000000000000000000000000000000000000000 * radix256 +
        0x83ffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000000000000000000000000000000 * radix256 +
        0x84000000000000000000000000000000000000000000003,
    w0 :=
      (((0x5803434276 * radix256 +
           0x3682d6948a94bd548ec854c4d571ba920f223529ab03f0d29543cb859957f1ab) * radix256 +
         0x64e4e8c3f24ec346a19b3eab9fdf598945250bd09c7a03a42e2a26475c52376d) : ℤ),
    w1 :=
      (((0x8b7f34dedb * radix256 +
           0x93fa725680f54372aa2d5cdc363b6b0cbc2a24813b0423fafe626d5fd320d2) * radix256 +
         0xeb1f1171db112bee676ffd5c5290a7087c2aa3af8bded87e3825897cd7b0628d) : ℤ),
    w2 :=
      (((0xcc5bf8d1e5 * radix256 +
           0x4a4539c65476bb7f0a46885638a30f803a1da5ebe8f8e130f4e3d197e414fb8a) * radix256 +
         0xb94c2441b33a947b26ddaa73727589b0084c3ad8b680051eb6abee4e461f106b) : ℤ),
    w3 :=
      (((0xf715405761 * radix256 +
           0x470507a1ccb202ebe941641f9270e968bf72fdae506ff208ff12ddea9ead1614) * radix256 +
         0x69c04acbfb9bcc2411056b3dfdb585f6e1083f1b111f61d763f8d44759a5fe2b) : ℤ),
    w4 :=
      (((0x5803434276 * radix256 +
           0x3682d6948a94bd548ec854c4d571ba920f223529ab03f0d29543cb8559db12d1) * radix256 +
         0xfd1bbc68cdc448350a2e578d418a81b863574bb53277ad102329d1aebdd88b73) : ℤ),
    q :=
      -(((0x337bf19c64 * radix256 +
            0xca1123ddcbec37eee3e1d89806c480d8fd99f4fad637135165ba9728ab1da209) * radix256 +
          0xf0da7f2c424e33a2e224fabb1e149000aefe49399fc8a8d69dfc85f0686b587b) : ℤ),
    nUb := (0x27e15d68fd34d0a0ccc65abef741a70000 : ℤ) },
  { k := 265, b := 690, Q := 708, N := 2,
    uLo :=
      0x80000000000000000000000000000000000000000000000 * radix256 +
        0x211fffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000000000000000000000000000000 * radix256 +
        0x21200000000000000000000000000000000000000000003,
    w0 :=
      (((0xfaadf6f96 * radix256 +
           0x3e2100fa051d06453a03e496ed5d5507fb0692c90cd9138e453d9d458530cb5f) * radix256 +
         0x5a02064eee9f5fa0fb973d4ac3d2d63ca7c9e384ac6954152141fff5490f6e51) : ℤ),
    w1 :=
      (((0x18d5153e03 * radix256 +
           0x87b8201fcba74978bc3e27ba0afd7765992a64aeda3ced672f093a60086baaee) * radix256 +
         0xa8cc41747b4a1facc2a5530afa53fd9ced1b68b63cd8548309528fbe564258da) : ℤ),
    w2 :=
      (((0x2460f54ea1 * radix256 +
           0x5654189d615e3ae7990f14f470ad9a4e4b952d0be9d99d58b7b05a8970725bba) * radix256 +
         0xf4cd5546161f82bfe12258cd252c70b3973dc98721e35232f5eb4916b760b7f6) : ℤ),
    w3 :=
      (((0x2bfbf18859 * radix256 +
           0xf372443467c3f4f30152f9c5c04d63e44b575f304e392e60eccaa7ea1dc3ecd4) * radix256 +
         0xe1076819107728d00f36e677981a75a2910985073448c4ebfca42c5416a193b7) : ℤ),
    w4 :=
      (((0xfaadf6f96 * radix256 +
           0x3e2100fa051d06453a03e496ed5d5507fb0692c90cd9138e453d9d457f8a2d87) * radix256 +
         0x9b371fe100af5e70db96f5be1b77c320c95f0aa133d9e3add54553e7d192b5b5) : ℤ),
    q :=
      -(((0x92a35ce6d * radix256 +
            0x49971f25c68a4333823a43231da0225d9e23d1e5cd63d9d8e9cb9d204f84d397) * radix256 +
          0x11a3fe9b04414d6c9cacd4bcf3f36d4dd0480e9698f0ffbfdf511845be52f4db) : ℤ),
    nUb := (0x28f329d4c47406512cb5d3245539b09d27 : ℤ) },
  { k := 266, b := 690, Q := 708, N := 2,
    uLo :=
      0x40000000000000000000000000000000000000000000000 * radix256 +
        0x84fffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000000000000000000000000000000 * radix256 +
        0x8500000000000000000000000000000000000000000003,
    w0 :=
      -(((0xabf68d7bd6 * radix256 +
            0xda576fdc1ed3f8e48832b952875aaae4167d44429082b946d03637c6ca2cf10a) * radix256 +
          0x42d3b4bc14192f86556a49bc776f5112f1dc93bab472b37a8ba2e523c3ff8caa) : ℤ),
    w1 :=
      -(((0x1108e185d05 * radix256 +
            0x377c677e0e1555c73c681963251db1fa53532109cdb0eb66fd1ed5774a402461) * radix256 +
          0xf0bf90941dabc0ebc6013f853a485ef984e19f9d14c90b4a10b0bca636be58b4) : ℤ),
    w2 :=
      -(((0x18f4933acc8 * radix256 +
            0x27a6397aa311d20b7e0b14326f895e7bf0102073c6de50ecc660f06cf9b2652e) * radix256 +
          0xdd121b46fe18c013814493b1d7c247f627642463fa719fb3e013b583701d97f5) : ℤ),
    w3 :=
      -(((0x1e2c2ee0f60 * radix256 +
            0xdde5a62cf6e2db23c66c68f4ed2d87a40f0e615f5ba476d51db9fef319c65d9a) * radix256 +
          0x50994a8c2960d943997ab30dc6c7742dc5f822333f351b77c3a990556d8f59d5) : ℤ),
    w4 :=
      -(((0xabf68d7bd6 * radix256 +
            0xda576fdc1ed3f8e48832b952875aaae4167d44429082b946d03637c6ab2a0d40) * radix256 +
          0x1e6c1502e96dc4609ee8a96c7e07a3eb071e86753dc4b6c37baf31603da2ffbe) : ℤ),
    q :=
      (((0x64978ae12e * radix256 +
           0x5d24f7a1ef415ce2b43560109dc307163cd5dcc73d2e32202ce89dd070b7cfdf) * radix256 +
         0x2ca60838fc1fec92696e68274d4bbaae036e0c6d9c33a05af30dfd3b446e6f08) : ℤ),
    nUb := (0x2a0b3b5853287174aaac16ecd8d2e9f8ec : ℤ) },
  { k := 267, b := 690, Q := 708, N := 2,
    uLo :=
      0x20000000000000000000000000000000000000000000000 * radix256 +
        0x215ffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000000000000000000000000000000 * radix256 +
        0x2160000000000000000000000000000000000000000003,
    w0 :=
      (((0x386b6d1c4c * radix256 +
           0x8841c5dc2ee11814578794b3dbedb63c7b3f35fd0253e4f3b05f7a4d60b9640c) * radix256 +
         0x85d5b4e9c1d93d5b3c10de0eb1c6e5f644ad97402f802f63969a5b63d72f6304) : ℤ),
    w1 :=
      (((0x596c49f74a * radix256 +
           0xcdbcfe03f9e2cb347e831943067f938e81f6cf20f938d05ead8fec7185f7dfb1) * radix256 +
         0xed867faa0f2c0122da5d529003597ceb0fba8f64eb95c76938a5aa87d3c93ab5) : ℤ),
    w2 :=
      (((0x830098dc3c * radix256 +
           0x5c8df9777a5de9df85a327631ca2359c2ae2c734f3a08a03d4d99fbdb79fafb1) * radix256 +
         0xbb744fef9585be7eba1824de2c3d7ee5fe9570e8db25acb7d11873f86b3c5d9e) : ℤ),
    w3 :=
      (((0x9e63d2dc13 * radix256 +
           0xa0f367ed9eeec7466488ed71e7b637e7228c997c31884b6dc8c47da06cf6baff) * radix256 +
         0x7d2c06f5afead7f6bc4200d28ab63d381cee740c4aabd7ea86421d5745bb9622) : ℤ),
    w4 :=
      (((0x386b6d1c4c * radix256 +
           0x8841c5dc2ee11814578794b3dbedb63c7b3f35fd0253e4f3b05f7a4d5ba30cb2) * radix256 +
         0xf067608eae4b830d29c000df6f500f52d1eed415b512ea6daf57d3e90648e05e) : ℤ),
    q :=
      -(((0x2100dcdafe * radix256 +
            0x457b3827cb01b32026fb848f2a91dd5206b79923f6e4eb6afd30722967acca43) * radix256 +
          0x3a6c00e92f2eb5d3e33bcb5d5dc47e9ac19abe0f4e62e395637e0ac822044c3c) : ℤ),
    nUb := (0x2b29b07738d589bca119d3622598f4845f : ℤ) },
  { k := 268, b := 690, Q := 708, N := 2,
    uLo :=
      0x10000000000000000000000000000000000000000000000 * radix256 +
        0x85ffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000000000000000000000000000000 * radix256 +
        0x860000000000000000000000000000000000000000003,
    w0 :=
      (((0x145a58d44a * radix256 +
           0xe7850f58c7003b2324434111f38aa03358f7b1857ec4bac793da3949996322da) * radix256 +
         0xc55743684e018c2a38c03f9de6fd0a5ed5900c51f5e0b715b4822cb8d6964dcf) : ℤ),
    w1 :=
      (((0x2042346042 * radix256 +
           0xe16d6c009bad3c3f5961e28d033dae1c99bc62315dfd17d526345fd857b55471) * radix256 +
         0xa0192e2c078a0e5fc7f4e614a2de75da3742bdf6fe227bdf0d7a5a5f08dc98e8) : ℤ),
    w2 :=
      (((0x2f420d122d * radix256 +
           0xb3ecdeb1e308528bfc93bf96f6789c6e8594d3eb8463d8f0bf5bb91816051829) * radix256 +
         0xe029fd515f49e7dfb906d24b799224520576b1de403692728cd56a73ab8eb018) : ℤ),
    w3 :=
      (((0x39234b137d * radix256 +
           0xe6dc389138f9a85d325561000f785d38dec89210e84424dff278d37793e324) * radix256 +
         0xaddcc5be3bf64ab11e08b8143ea2a5164b5bba72118051ea739c8b924969016) : ℤ),
    w4 :=
      (((0x145a58d44a * radix256 +
           0xe7850f58c7003b2324434111f38aa03358f7b1857ec4bac793da394998783b52) * radix256 +
         0xa6608ab23af037a8f4f9502f4dc4530bae3c2073de4f175ce576b180aac75ad) : ℤ),
    q :=
      -(((0xbe7db8bf7 * radix256 +
            0xf9e85ca7d4ad011c351ea17b0fb30de940c4b0abdf385d0d925a268fb218787b) * radix256 +
          0x85c33512a52f05d665cb07ed568e0ba90fd3ca84a133db0e8a01c8d9d351d53c) : ℤ),
    nUb := (0x2c4ea82b5f84d5de46d62733e74e511a00 : ℤ) }
]

private lemma certs_239_268_ok :
    checkFiveDBatch 239 268 certs_239_268 = true := by
  decide +kernel

/-- For $239 \le k \le 268$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_239_to_268_le_620 {k n : ℕ} (hk_lo : 239 ≤ k) (hk_hi : k ≤ 268)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 239 268 certs_239_268
    certs_239_268_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
