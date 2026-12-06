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
# Certified 5D LLL Bounds ($n \le 620$) for $389 \le k \le 418$

Verifies 5-dimensional inhomogeneous LLL certificates for $389 \le k \le 418$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_389_418 : List FiveDCert := [
  { k := 389, b := 710, Q := 728, N := 1,
    uLo :=
      0x7ffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000000 * radix256 +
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
         0xfc345c8347f33a7062e0eb3f4263356999dafb38becdc53abaa75ec89a299d8a) : ℤ),
    q :=
      -(((0x28b819f6496a2d * radix256 +
            0x943d0ae3105b58c146857acdff4cb540c625de67efd7011dffa4095333ae2bdc) * radix256 +
          0xb2908158490eafe4098e840d278538eb2bd3c08f6ac16c71ee9a2c20473655d1) : ℤ),
    nUb := (0x2cf6cde01c3fd3a780ad1800a9212086b77 : ℤ) },
  { k := 390, b := 710, Q := 728, N := 1,
    uLo :=
      0x3ffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x459c1e7b5dbb8c * radix256 +
            0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
          0xfc345c8347f33a7062e27cf33fbc50516355ea1196d18853a4e136895f6c01ce) : ℤ),
    w1 :=
      -(((0x6e543871a725b9 * radix256 +
            0xe16c650eadfd58aaa9568c8f4bd34e9b397355cc7b270491e1897cf588fa30b9) * radix256 +
          0xaec4dddb9101ea546a1243cf13563b243d7b931abbe44723cc1d822a5fb03b94) : ℤ),
    w2 :=
      -(((0xa1a108fdcccc4e * radix256 +
            0xbacf44c19fd1f7fa17b0c1c90d9ffe851ee2a4ab1bdb3e413e7c739e9504821d) * radix256 +
          0x697199d8626f3ed9ef600657c24b9971873e7691983a80b079bed2fe8d2ce8dd) : ℤ),
    w3 :=
      -(((0xc36b6623b909ba * radix256 +
            0x15204c3ff1474bee5e99a77bf1ec599e70c363ad884b5e3819d930a6df4ab7f7) * radix256 +
          0x3c792045552a94b0627c399743040d797cd175aa5dc676225dc89a6ebcf45173) : ℤ),
    w4 :=
      -(((0x459c1e7b5dbb8c * radix256 +
            0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
          0xfc345c8347f33a7062e1b419410fc2dd7e9872a52acfa6c72fc44aa8fccacfac) : ℤ),
    q :=
      (((0x28b819f6496a2d * radix256 +
           0x943d0ae3105b58c146857acdff4cb540c625de67efd7011dffa4095333ae2bdc) * radix256 +
         0xb2908158490eafe4085fee4e7c3c1f52e7ba2c38b3ebf72d800827c1065e79ed) : ℤ),
    nUb := (0x2dc78b368fb50865e17d0d643200e05c164 : ℤ) },
  { k := 391, b := 710, Q := 728, N := 1,
    uLo :=
      0x1ffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x459c1e7b5dbb8c * radix256 +
            0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
          0xfc345c8347f33a7062e27cf33fbc50516355ea1196d18853a4e136895f6c01ce) : ℤ),
    w1 :=
      -(((0x6e543871a725b9 * radix256 +
            0xe16c650eadfd58aaa9568c8f4bd34e9b397355cc7b270491e1897cf588fa30b9) * radix256 +
          0xaec4dddb9101ea546a1243cf13563b243d7b931abbe44723cc1d822a5fb03b94) : ℤ),
    w2 :=
      -(((0xa1a108fdcccc4e * radix256 +
            0xbacf44c19fd1f7fa17b0c1c90d9ffe851ee2a4ab1bdb3e413e7c739e9504821d) * radix256 +
          0x697199d8626f3ed9ef600657c24b9971873e7691983a80b079bed2fe8d2ce8dd) : ℤ),
    w3 :=
      -(((0xc36b6623b909ba * radix256 +
            0x15204c3ff1474bee5e99a77bf1ec599e70c363ad884b5e3819d930a6df4ab7f7) * radix256 +
          0x3c792045552a94b0627c399743040d797cd175aa5dc676225dc89a6ebcf45173) : ℤ),
    w4 :=
      -(((0x459c1e7b5dbb8c * radix256 +
            0x4d2f5a2b9da1ffe962d111c14c86995a734d77648b500373e1e573a2554c04dc) * radix256 +
          0xfc345c8347f33a7062e218864066099770f72e5b60d0978d6a52c0992e1b68bd) : ℤ),
    q :=
      (((0x28b819f6496a2d * radix256 +
           0x943d0ae3105b58c146857acdff4cb540c625de67efd7011dffa4095333ae2bdc) * radix256 +
         0xb2908158490eafe407c83f0227414bccd34ea65722804bc50e30afa134a1f2eb) : ℤ),
    nUb := (0x2e9b8504b51bdc3217316153826535642fa : ℤ) },
  { k := 392, b := 710, Q := 728, N := 1,
    uLo :=
      0xffffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0xb6b59fb9a804e * radix256 +
           0x27b930c1bca41698840ec5e6cea2d0b8bb81f851a926c913cdcfe4849de64795) * radix256 +
         0x77aaa94a54e81af0e490ddb9e478631a134980742bd58fb0687969870bcf1b87) : ℤ),
    w1 :=
      (((0x1219670a056745 * radix256 +
           0x9988599300f079fe24a6404e81d70dc5972a20b3f5a925aee93fd98f953492fa) * radix256 +
         0x5845ff0e8fe8ae4c11025cac1fae678a7ea0f941c7a1ada3110d621106469d97) : ℤ),
    w2 :=
      (((0x1a83cfdd29d274 * radix256 +
           0x5246e6861e862e46858264deb463fcb42056ecf7ae3b90b5c9e51f08713374bc) * radix256 +
         0x3d520efa132a5fe4e7d80baf015f1375c35b03018e9e8481126af46b51cba24c) : ℤ),
    w3 :=
      (((0x200ee29d17f533 * radix256 +
           0x1559e712ee560e63cd7ceb8f3cecc7d1abcab00d497a44b46f604e39aa610bc) * radix256 +
         0x9f40eea3fa6f8b5286325aea1ea40f0e6dfdca2d2932690402249321e27f5092) : ℤ),
    w4 :=
      (((0xb6b59fb9a804e * radix256 +
           0x27b930c1bca41698840ec5e6cea2d0b8bb81f851a926c913cdcfe4849de64795) * radix256 +
         0x77aaa94a54e81af0e490d57d23de34ef364937012327fc5d6bef83e7d3b9958b) : ℤ),
    q :=
      -(((0x6ae0d0e6ae6f7 * radix256 +
            0x71cf28d1444c6365a0977a67b3343d0cdba828624c825c9b1b6ff50af74e4b64) * radix256 +
          0xe09b55c43b00935b2c7e08c0bb3a4a597ac7459126ab5d43b9247c8f033a734f) : ℤ),
    nUb := (0x2f72c5f796e313868bca68527e96b5b0000 : ℤ) },
  { k := 393, b := 710, Q := 728, N := 1,
    uLo :=
      0x7fffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0xb6b59fb9a804e * radix256 +
           0x27b930c1bca41698840ec5e6cea2d0b8bb81f851a926c913cdcfe4849de64795) * radix256 +
         0x77aaa94a54e81af0e490ddb9e478631a134980742bd58fb0687969870bcf1b87) : ℤ),
    w1 :=
      (((0x1219670a056745 * radix256 +
           0x9988599300f079fe24a6404e81d70dc5972a20b3f5a925aee93fd98f953492fa) * radix256 +
         0x5845ff0e8fe8ae4c11025cac1fae678a7ea0f941c7a1ada3110d621106469d97) : ℤ),
    w2 :=
      (((0x1a83cfdd29d274 * radix256 +
           0x5246e6861e862e46858264deb463fcb42056ecf7ae3b90b5c9e51f08713374bc) * radix256 +
         0x3d520efa132a5fe4e7d80baf015f1375c35b03018e9e8481126af46b51cba24c) : ℤ),
    w3 :=
      (((0x200ee29d17f533 * radix256 +
           0x1559e712ee560e63cd7ceb8f3cecc7d1abcab00d497a44b46f604e39aa610bc) * radix256 +
         0x9f40eea3fa6f8b5286325aea1ea40f0e6dfdca2d2932690402249321e27f5092) : ℤ),
    w4 :=
      (((0xb6b59fb9a804e * radix256 +
           0x27b930c1bca41698840ec5e6cea2d0b8bb81f851a926c913cdcfe4849de64795) * radix256 +
         0x77aaa94a54e81af0e490d99b842b4c04a4c95bbaa77ec606ea3476b76fc45889) : ℤ),
    q :=
      -(((0x6ae0d0e6ae6f7 * radix256 +
            0x71cf28d1444c6365a0977a67b3343d0cdba828624c825c9b1b6ff50af74e4b64) * radix256 +
          0xe09b55c43b00935b2c77c7f7db853e7a618f83e8e5928744af212d5c1ae3bdad) : ℤ),
    nUb := (0x304d58d859cf9d3eac7e9bb49a158eb7115 : ℤ) },
  { k := 394, b := 710, Q := 728, N := 1,
    uLo :=
      0x3fffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x3bdb072c073d4 * radix256 +
           0x57ec6e8790ed6cd1fdf96ca50dad63cb49b63a3e678d8d3f7323f96b6e19744) * radix256 +
         0x3cfb2d23c1b8288537a846a893e8f3c7f61bb8f394bef7ea693ac66da824b107) : ℤ),
    w1 :=
      (((0x5ede6cbfd5da4 * radix256 +
           0xf1b2d4cb3852efb3b9fe88e078a279d3cadea61058ca833bfdce41bafb8f9efe) * radix256 +
         0xdf61c72d25ecf21b78899f2f0d2dee613f06b9082fe16fd2691753cf8e26413) : ℤ),
    w2 :=
      (((0x8afaf820a4a15 * radix256 +
           0xab7a1aa5e6ef07cd082b300d6610a9a07dad49e01fdbae9598adc48d39d9b24e) * radix256 +
         0x5a555fa04e142b784ac4ecd330aca756cb150714bbae246eae58e8eb21e25d54) : ℤ),
    w3 :=
      (((0xa8092d994b489 * radix256 +
           0xedbcb5e0409ceeba1ff5a055a061a9a01bf9511c9ebc901ce2ad24f5221c5979) * radix256 +
         0x94f22e394bcf2d42138b3893d6d33f2bf32ceb75e59c7ea6166bc8e7dead407e) : ℤ),
    w4 :=
      (((0x3bdb072c073d4 * radix256 +
           0x57ec6e8790ed6cd1fdf96ca50dad63cb49b63a3e678d8d3f7323f96b6e19744) * radix256 +
         0x3cfb2d23c1b8288537a845fbdeff358d245afd5872896b6a5dd69c97d29dc6b5) : ℤ),
    q :=
      -(((0x23036593ce9d0 * radix256 +
            0xec340de2bf4418e69a1ef21627c7a3971643426c7251aa68069c022444ae07b9) * radix256 +
          0xd0faef4f10a6a69c7fe15b85d131f5c65c5e644aef81bef9804005a1aad23281) : ℤ),
    nUb := (0x312b488c7453c20375849c4ddc96c59fc3c : ℤ) },
  { k := 395, b := 710, Q := 728, N := 1,
    uLo :=
      0x1fffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x3bdb072c073d4 * radix256 +
            0x57ec6e8790ed6cd1fdf96ca50dad63cb49b63a3e678d8d3f7323f96b6e19744) * radix256 +
          0x3cfb2d23c1b8288537a846a893e8f3c7f61bb8f394bef7ea693ac66da824b107) : ℤ),
    w1 :=
      -(((0x5ede6cbfd5da4 * radix256 +
            0xf1b2d4cb3852efb3b9fe88e078a279d3cadea61058ca833bfdce41bafb8f9efe) * radix256 +
          0xdf61c72d25ecf21b78899f2f0d2dee613f06b9082fe16fd2691753cf8e26413) : ℤ),
    w2 :=
      -(((0x8afaf820a4a15 * radix256 +
            0xab7a1aa5e6ef07cd082b300d6610a9a07dad49e01fdbae9598adc48d39d9b24e) * radix256 +
          0x5a555fa04e142b784ac4ecd330aca756cb150714bbae246eae58e8eb21e25d54) : ℤ),
    w3 :=
      -(((0xa8092d994b489 * radix256 +
            0xedbcb5e0409ceeba1ff5a055a061a9a01bf9511c9ebc901ce2ad24f5221c5979) * radix256 +
          0x94f22e394bcf2d42138b3893d6d33f2bf32ceb75e59c7ea6166bc8e7dead407e) : ℤ),
    w4 :=
      -(((0x3bdb072c073d4 * radix256 +
            0x57ec6e8790ed6cd1fdf96ca50dad63cb49b63a3e678d8d3f7323f96b6e19744) * radix256 +
          0x3cfb2d23c1b8288537a84652397414aa8d3b5b2603a431aa6388b182bd613bde) : ℤ),
    q :=
      (((0x23036593ce9d0 * radix256 +
           0xec340de2bf4418e69a1ef21627c7a3971643426c7251aa68069c022444ae07b9) * radix256 +
         0xd0faef4f10a6a69c7fe0d7be7182cf8fa5f9e9417ffb3546247d6f23688b67ef) : ℤ),
    nUb := (0x3441cef9467191f1516d14a360ef7ade0a6 : ℤ) },
  { k := 396, b := 710, Q := 728, N := 1,
    uLo :=
      0xfffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x398303eddda829 * radix256 +
           0x2b6fde82e147ebe313f3ab16c93e9b9d243b46eb95e793be0587dc2f8db014ce) * radix256 +
         0x712f761f23431d6c27d69f0adfea83d72fe15d96039ef161e9fbacfc81e824e) : ℤ),
    w1 :=
      (((0x5b276d5e9736f6 * radix256 +
           0x917bbfeaacb8594109959c80249b745c3b5d2b163afaf54e846a1e03b57b914c) * radix256 +
         0x3e2e684748f8f243a69b2485dad3d4570889ed4adfc74937e1eff52574a92ee) : ℤ),
    w2 :=
      (((0x8589c8714a293e * radix256 +
           0xf5260305fdf6f1a600bef528814c2347f8f12c90143f0c0b8c609fd832124214) * radix256 +
         0xec17508ffa02320e11e7f6c7503afbb1ba32ed06f82764912b1671e2bf8afa0b) : ℤ),
    w3 :=
      (((0xa174bac76e28bf * radix256 +
           0x512fc78f59908f63c6fe586887a79ccdb450b7d0ec5513a07b9a03ebdcbd5b75) * radix256 +
         0x30abe817ee9859320ef870913120dcf858db3f2940370b2b59158ed8c8a34113) : ℤ),
    w4 :=
      (((0x398303eddda829 * radix256 +
           0x2b6fde82e147ebe313f3ab16c93e9b9d243b46eb95e793be0587dc2f8db014ce) * radix256 +
         0x712f761f23431d6c27d6758e76cc73fd372cb5b22f569cd6b6e93a775656c03) : ℤ),
    q :=
      -(((0x21a46970b98ecd * radix256 +
            0x660be167cb706d5df5a1f1695b5cd8bf1721e42aa51361907ee241d427cb7c7d) * radix256 +
          0xfccfef22825b5d4d77f045120a023b0aff676bc62f76259e42bfd0d9c47558a0) : ℤ),
    nUb := (0x3530b117865afb9e5e274551221325df000 : ℤ) },
  { k := 397, b := 710, Q := 728, N := 1,
    uLo :=
      0x7ffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1b06274f1b717b * radix256 +
            0xa6dde1c279622029dbc1abd3ef688091ac53d5aea40e2588098dc362f84234b6) * radix256 +
          0xf2654ba299bc319c9fcc1298886c5fee899d1d607c59a428313c594ba0923a4a) : ℤ),
    w1 :=
      -(((0x2ad5039260b195 * radix256 +
            0x22e17b671db444d32bb422028cc8adf01c6d7490a5747e2ebc27b6bb89556d7f) * radix256 +
          0xf32c65b486fcf97af08fe4df1633954bb2f5775432add20e0e5930a0b1cfbd8b) : ℤ),
    w2 :=
      -(((0x3ebf7481115632 * radix256 +
            0x5ef8d0fee0572f81f59142a74fe3bf9c08f8c12fe05faec9cb8ee7ff2dd770d6) * radix256 +
          0xefde1ac0f39fbee4697d75af62278e3569c0001af3101db45e6bacd4e2612101) : ℤ),
    w3 :=
      -(((0x4bddb66151b703 * radix256 +
            0xac00cde7a6128c9c3e15835603e1144f749c00c5a3b249f3035decf2d041652a) * radix256 +
          0xdc0ff52d6761c2ca3044a2b9c2cfc2184f1eb57abf3958b18e8e5344a430c937) : ℤ),
    w4 :=
      -(((0x1b06274f1b717b * radix256 +
            0xa6dde1c279622029dbc1abd3ef688091ac53d5aea40e2588098dc362f84234b6) * radix256 +
          0xf2654ba299bc319c9fcc11fc9547b1f6592a8c355d01740971836565a9a780f9) : ℤ),
    q :=
      (((0xfcedc43454019 * radix256 +
           0x7c0399a4a45224a94ff2762e9d602d5e70199ee2016658a6b299f358911338c9) * radix256 +
         0xc71a11ed40c7de50c4c2b2bba8bea7d9f827195e4907f81a3f848710708acc) : ℤ),
    nUb := (0x362338d7395568ef696f1a94880282b69fd : ℤ) },
  { k := 398, b := 710, Q := 728, N := 1,
    uLo :=
      0x3ffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x102528a8d77769 * radix256 +
            0x6b7893dff5a2bc012396b80e7f03009ccdf1a2d756ba858e6d06bc17e6386c36) * radix256 +
          0xd77ab405a08f7d5be57fac45b5b29c8f89a1a5f60bb52ba4144c6779828d23fb) : ℤ),
    w1 :=
      -(((0x1996e6d909caad * radix256 +
            0x4b62ab2c363fd0416a41e01029c80c7d63501b6890137820a00c8d84fe655b2d) * radix256 +
          0xaaa11439dc577b33a38f84ab903050927360095d26f27f96d7aab1412ad9d8b5) : ℤ),
    w2 :=
      -(((0x257ce5c91410cd * radix256 +
            0xf4d6097225f8890986b10cb5541efe5c82d228304421e29f2e64d922b4e331a9) * radix256 +
          0xa68d5997124a56271da671f1577cd1f90478976049b351ff50a33aba74a6f3fd) : ℤ),
    w3 :=
      -(((0x2d533e6805060e * radix256 +
            0xcfd9cab54c13d3ebecb3366fe7b479b6bc1fd0bf428de2b13bd0f00e65258dd3) * radix256 +
          0xe2c434d89f7a143a438ffb4b8dabf5488879917209b089689dabcd551b1e2469) : ℤ),
    w4 :=
      -(((0x102528a8d77769 * radix256 +
            0x6b7893dff5a2bc012396b80e7f03009ccdf1a2d756ba858e6d06bc17e6386c36) * radix256 +
          0xd77ab405a08f7d5be57fac171fec167310d60cd0b601542de7150e8f2ebdaf4e) : ℤ),
    q :=
      (((0x971be30325343 * radix256 +
           0xdfea174c409d144046ab2801aac50be0955e78913958f2923305d16d182ceef6) * radix256 +
         0xd32660343bc7fdd7be1020660252fb599c6b6b7090dd56eea5e96148869ab41c) : ℤ),
    nUb := (0x371972116f860accfbceda438d941fbe760 : ℤ) },
  { k := 399, b := 710, Q := 728, N := 1,
    uLo :=
      0x1ffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x2008e417aa16e9 * radix256 +
            0x57549d9e794eef6bfb48e4dfef831948b054ecfb911c80a87c8ab4284d344895) * radix256 +
          0x8b40f0b285855b695f899a6e5c7cdfdd36cc2f5f3f4281ce743b1d6a3813721f) : ℤ),
    w1 :=
      -(((0x32c61accaa7e90 * radix256 +
            0xebe68b617d7ed2b90df31fb8feacd759c571d5ce29581bc9545e34b3439c7119) * radix256 +
          0xc277819e3df1b1717df0626ee6ea679c1c69f96f1c3df94b108e624bd046a4b1) : ℤ),
    w2 :=
      -(((0x4a61e1122f0831 * radix256 +
            0x5030b6da455f2e9d40a827fb0ec7d366b23baf37dac0b61dc8841a88f869b5e0) * radix256 +
          0x3cdd8057e2e7140cf78ba7b264e0b1c712bec1f1650d8b47d13cbf0f2708599) : ℤ),
    w3 :=
      -(((0x59eecfc9efc6a8 * radix256 +
            0x45a6ddb0f9feec556a802757bf39f427c163606e9695f06974e9c57b8332f02d) * radix256 +
          0xeca827edb3d4a93a0a8d2202b1fbb30163cec483640acae9c573ee85dbb50f9e) : ℤ),
    w4 :=
      -(((0x2008e417aa16e9 * radix256 +
            0x57549d9e794eef6bfb48e4dfef831948b054ecfb911c80a87c8ab4284d344895) * radix256 +
          0x8b40f0b285855b695f899a40251a60763f9c8f3be171578e07caed0f998eae4b) : ℤ),
    q :=
      (((0x12bd36b50067a7 * radix256 +
           0x9491edc3042fe34d12aa3ad90f29be11151ce8d2983b9b20d7d3808af6682884) * radix256 +
         0x373690ebb86c56081e670f9d06619a9f3d6940dc906999f9f77e314b373ff665) : ℤ),
    nUb := (0x381368bdefe5fb027c00bb87c724a9ac6c5 : ℤ) },
  { k := 400, b := 710, Q := 728, N := 1,
    uLo :=
      0xffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x370a5fd0eb65ee * radix256 +
            0xd0e90c8def170d8af3bbb68e27a387dabf0596f0b6043d368a204dc774defa24) * radix256 +
          0x25f8422a5a8d0a9912ea64755a3d409c33f5b5f0f9a4dce78f28f2130f565815) : ℤ),
    w1 :=
      -(((0x573cb700e648a8 * radix256 +
            0x771b264e9bdd07bf77d78875a53aaa1e4ea440330d498c712104188578a356e9) * radix256 +
          0xb741c98886c6a8d758b8fbf24cbe51c9b21c49ce91906dd63331468383fcb1ee) : ℤ),
    w2 :=
      -(((0x7fccd5fe534712 * radix256 +
            0x8f69b3959520e1273b7f7a61740ee3d1a6d986d7cee8b63457fa494788f12281) * radix256 +
          0x4b5c4e93e8688d79e25961ecb30829eb2b74cae1a40bd6b3ed0cbf288bd5a3fb) : ℤ),
    w3 :=
      -(((0x9a84ae7ce2cf50 * radix256 +
            0xf5c6b982c4311a8b37dbbbf023d2965c9257540a1bf99dd27cb928a4b763385) * radix256 +
          0x175fbe65a36ce51dc22a7eb272a64f898731774619cf80176323984a42cd067e) : ℤ),
    w4 :=
      -(((0x370a5fd0eb65ee * radix256 +
            0xd0e90c8def170d8af3bbb68e27a387dabf0596f0b6043d368a204dc774defa24) * radix256 +
          0x25f8422a5a8d0a9912ea644da62ec689bb018939a3e4b1daa610073ea871f343) : ℤ),
    q :=
      (((0x2032572ffae2b9 * radix256 +
           0xa63219c0acc5fa34841bd1e77d9722438f9ea94257454f3a96e3cabe03c45cc5) * radix256 +
         0x9149875e2c399e3e45ced529a4fe068a0c1d5f5276c3c5fcbb1271b6f419a164) : ℤ),
    nUb := (0x391128f373d33a08206bb2b3c4194000000 : ℤ) },
  { k := 401, b := 710, Q := 728, N := 1,
    uLo :=
      0x7fffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x45ff05b48f4b9f * radix256 +
            0x117155a6bf21b7e0b4caa6918f1258e3734db60a1c5629558f7bdd4e1cfabc5b) * radix256 +
          0x3c60d7e6bcc63477eccc9adbb24724cc002eb2d588400960d9bc72546483cefa) : ℤ),
    w1 :=
      -(((0x6ef0fa76af5669 * radix256 +
            0xfb69f7ccc616b8f2fe953360142be0e112ec434becd25282f410f2b84bfbcf4b) * radix256 +
          0x1de76f240fabc013098dd50322cf5f1aaf0dabcea55a5384b49f7b06be4a0cf) : ℤ),
    w2 :=
      -(((0xa286ae6857b7e7 * radix256 +
            0xf5928b83a0a029a7a20891855d60e680d83d25b0750b6502bd3fe49f569e34fd) * radix256 +
          0x32d78be032367d1d04d8e7b0d1519579967b95571c45a3dc810754ca72e0d741) : ℤ),
    w3 :=
      -(((0xc4810e2f9e7bbf * radix256 +
            0x39cee14730e6dcf787b4f40250202fabaafed0069119842e920b95cde2b8878b) * radix256 +
          0xf4d9f3d115b05866d84ba420a448762fd6b4617292059df87eec4013dc14e227) : ℤ),
    w4 :=
      -(((0x45ff05b48f4b9f * radix256 +
            0x117155a6bf21b7e0b4caa6918f1258e3734db60a1c5629558f7bdd4e1cfabc5b) * radix256 +
          0x3c60d7e6bcc63477eccc9ac2735b5478e2110fa6e69d6cccc74a91e2d188664a) : ℤ),
    q :=
      (((0x28f1f4c2200aca * radix256 +
           0xe9f8a22606f5011249ca8cce851987fd9f9e8d41d07c292d6495156a2f0112ef) * radix256 +
         0xc57d9f0b8434878943cc69c52720e7eb3b9447306dfc1d198039b63a418fd940) : ℤ),
    nUb := (0x3a12bee7e2ee7eec3d617a21be9719747d4 : ℤ) },
  { k := 402, b := 710, Q := 728, N := 1,
    uLo :=
      0x3fffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x458b26e80b64f3 * radix256 +
            0xea11c9c723e5ead64296b22fb1cdc815d473c52c7d7cf7984152b3b6e3fc1339) * radix256 +
          0x98c7ed29e9eae90c490ba6238f1a93e9870a686733efc9538856190f384f2f8e) : ℤ),
    w1 :=
      -(((0x6e39540a2a6832 * radix256 +
            0xbacf82a82b844a3474efa243901b17c3887f210b07d95c0fe40b041dcdb92326) * radix256 +
          0xdff8676c1ce6c4e31353c54e6e4c3730b240a42916b620db036fdca7c3e2e11a) : ℤ),
    w2 :=
      -(((0xa179a3857f9932 * radix256 +
            0x9ee20f8d540787cc05839f972d65261ac84dffa837b27ab220b788612b4da92f) * radix256 +
          0x9618ad7ec47ceb3cad3c48a9fe2ba3b9bd3950768ba1ef06d0616bacb57b1622) : ℤ),
    w3 :=
      -(((0xc33bc42e7a3df2 * radix256 +
            0xf1b5a4502b6c114837a56560a09abdbbf9c98cb2a9babcccded2470678b08b74) * radix256 +
          0x75ef86ab320397c48feb32edcbe93b56d98d681cec91b93dcd2c6024fa22d443) : ℤ),
    w4 :=
      -(((0x458b26e80b64f3 * radix256 +
            0xea11c9c723e5ead64296b22fb1cdc815d473c52c7d7cf7984152b3b6e3fc1339) * radix256 +
          0x98c7ed29e9eae90c490ba6170489f7ae63b426fdd89a42df7ccc227ca0a8bfd9) : ℤ),
    q :=
      (((0x28ae2d221f033e * radix256 +
           0xd0bdb8e1079e5f5e3258f013de4d4fadb40b5bde8a5c6477a2b85066e9bd0fed) * radix256 +
         0x47307a4232fbdbd6ca4832bf32f58b9aab8a5a92cf4beab2d427b674a26ac1ca) : ℤ),
    nUb := (0x3b1836f08f460ac58112c07650f3d213ea0 : ℤ) },
  { k := 403, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0xb5ef77859f334a * radix256 +
           0xe65b607f31b916b110065f677358c5c14c3c43329d0ef6d2a8bbd47326a37cf6) * radix256 +
         0x903673705f36c9e72583ddedd258d5353aa8d43e2baec82f160899008bca5681) : ℤ),
    w1 :=
      (((0x1205c5e539082fb * radix256 +
           0xa2e9a5df3d36acec6ce447d8dd1b8287944546995b010d2feea828d1d48307bd) * radix256 +
         0xd87be62b9357fb489225f2eaae7338401ef450952579732e7c9ca9c9d9e4f378) : ℤ),
    w2 :=
      (((0x1a670e2951579a2 * radix256 +
           0xb55092c61fdfed0efc3a8fb746b3503ab3ca7d6fa1cdf316cec2111d934c26ab) * radix256 +
         0xd87bc9efbeeb6a04615ec9c74ce1eb0b5d16d855fba306d681377a873fb9270e) : ℤ),
    w3 :=
      (((0x1fec1ddbf4b330c * radix256 +
           0x453dcdb21980e190ca2f6e892833fe60ca30889e35e92e57079c4feb1b002af5) * radix256 +
         0xd14322f51d2ea59b2e714081f712a1a2e88125f1eb23346b4c382dac5791a182) : ℤ),
    w4 :=
      (((0xb5ef77859f334a * radix256 +
           0xe65b607f31b916b110065f677358c5c14c3c43329d0ef6d2a8bbd47326a37cf6) * radix256 +
         0x903673705f36c9e72583dddd6ab5b6156a75c2f43474aad2e55e3845bb407f7e) : ℤ),
    q :=
      -(((0x6a6ce6cdf14fb0 * radix256 +
            0xbc8e45600b7d963b5cdde87169c2bcc648090366bdf2165d45ec545eaddf8ac7) * radix256 +
          0x484572bb342131616ca22ea9babd198014388b6fe969f3f3913cca8105d67654) : ℤ),
    nUb := (0x3c219d8271cdb117ae2e64a1e861bc864dc : ℤ) },
  { k := 404, b := 710, Q := 728, N := 1,
    uLo :=
      0xfffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x936172f2264ce * radix256 +
            0x2f47deaf1cf2a741b644481b5ca4d36475b3e963ab0fb5ca223eadb1e329b502) * radix256 +
          0x9b317a9c0a4bc6d610156303923c459e64bc73dbca0d0332e04c993065cff730) : ℤ),
    w1 :=
      -(((0xe997c308938f9 * radix256 +
            0x9c323ff42c9acaed391958222da0840233fd21754d7a82d3a498e511445796e9) * radix256 +
          0xe2e0a6dd00acf1b1f86819caa5b8ed4089204bd511589f0f8ead8f5a7632a4a) : ℤ),
    w2 :=
      -(((0x156351151d54a4 * radix256 +
            0x2cc5f13d78599c070ecb8dff2d5031766275fd102ce003c88309d58d16192326) * radix256 +
          0xccacecd3f16ecea5db20de9a9b5ea99005d64c3ccd3ee817b9acac06d7830b41) : ℤ),
    w3 :=
      -(((0x19dbff45215042 * radix256 +
            0xf8e69ba3e816181c91a90c64ae438f2c5a7e9543fc81937d300bce13f2542b2a) * radix256 +
          0xb4730f25858fab8ef4d2c4b11ff0ea29a1822f54d8f868e3ffe7095fe092143d) : ℤ),
    w4 :=
      -(((0x936172f2264ce * radix256 +
            0x2f47deaf1cf2a741b644481b5ca4d36475b3e963ab0fb5ca223eadb1e329b502) * radix256 +
          0x9b317a9c0a4bc6d61015630327ec3a3abf49bc69b36a298bc3d805dcda9f323a) : ℤ),
    q :=
      (((0x563650166d42b * radix256 +
           0x6cea61450fa823ab82d51006d0fbb09dbe493811a26acd09825a375f612de1e6) * radix256 +
         0x72fc8fd1c5bf08450f711f3fe66127e39028ba38608c069bbe3167d9fb183bbf) : ℤ),
    nUb := (0x3d2eff32672446946620a7fbac5b9039000 : ℤ) },
  { k := 405, b := 710, Q := 728, N := 1,
    uLo :=
      0x7ffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x126fda9991e53a * radix256 +
            0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
          0x5fa31b2c9bde13cd70ea42306df8ae54d60011c5ad98157d1ddaa8f86783d97e) : ℤ),
    w1 :=
      -(((0x1d38ca9c703b75 * radix256 +
            0x2967195122fc6dc1242628241bedfbefa0713977f8ba3910b163264feb0bfd24) * radix256 +
          0xdd8d02c6eff983a1fddfc9164d1dffb70da60c3c3e574f00d0040238e063f4ef) : ℤ),
    w2 :=
      -(((0x2acf2950b2f37b * radix256 +
            0xee1952cf1fa9cbafafade6a1b56911e9b0a58277eca8c64138d793ebacae46cc) * radix256 +
          0xf28f35dd7d8d373eb3cf11cb817674cd91ebf04b50022a0cfb0af1a8439695b0) : ℤ),
    w3 :=
      -(((0x33c24e1aa0d39d * radix256 +
            0xf3801ee705cb841486779af97fe743b0f329cfa45d585c3d2455ae8e2a08906d) * radix256 +
          0x8bed39f3ec9777d7cd8d502d09773ce60bc0c657dc305b38beeae688e8435da1) : ℤ),
    w4 :=
      -(((0x126fda9991e53a * radix256 +
            0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
          0x5fa31b2c9bde13cd70ea4230039371126fd85601137e8e54b6e5a1492051a016) : ℤ),
    q :=
      (((0xac8f002de563a * radix256 +
           0x9c7c212ca804c18b93505621fc0c0146c7d698fcf1640f4f4fb884e89af77b61) * radix256 +
         0x7de9e79a541b6fd48cf5878d390dac7d90cffd08f3912665a392c4f31fdfbc5c) : ℤ),
    nUb := (0x3e4068b56ca6a7a193e73ed09252cdf9ab3 : ℤ) },
  { k := 406, b := 710, Q := 728, N := 1,
    uLo :=
      0x3ffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x126fda9991e53a * radix256 +
            0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
          0x5fa31b2c9bde13cd70ea42306df8ae54d60011c5ad98157d1ddaa8f86783d97e) : ℤ),
    w1 :=
      -(((0x1d38ca9c703b75 * radix256 +
            0x2967195122fc6dc1242628241bedfbefa0713977f8ba3910b163264feb0bfd24) * radix256 +
          0xdd8d02c6eff983a1fddfc9164d1dffb70da60c3c3e574f00d0040238e063f4ef) : ℤ),
    w2 :=
      -(((0x2acf2950b2f37b * radix256 +
            0xee1952cf1fa9cbafafade6a1b56911e9b0a58277eca8c64138d793ebacae46cc) * radix256 +
          0xf28f35dd7d8d373eb3cf11cb817674cd91ebf04b50022a0cfb0af1a8439695b0) : ℤ),
    w3 :=
      -(((0x33c24e1aa0d39d * radix256 +
            0xf3801ee705cb841486779af97fe743b0f329cfa45d585c3d2455ae8e2a08906d) * radix256 +
          0x8bed39f3ec9777d7cd8d502d09773ce60bc0c657dc305b38beeae688e8435da1) : ℤ),
    w4 :=
      -(((0x126fda9991e53a * radix256 +
            0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
          0x5fa31b2c9bde13cd70ea423038c60fb3a2ec33e3608b51e8ea602520c3eabcca) : ℤ),
    q :=
      (((0xac8f002de563a * radix256 +
           0x9c7c212ca804c18b93505621fc0c0146c7d698fcf1640f4f4fb884e89af77b61) * radix256 +
         0x7de9e79a541b6fd48cf58739c14c1d91174ed9a20f34f388de5892f16ff9089a) : ℤ),
    nUb := (0x3f55e6e0ddd0880f086f27c1552434a0ae0 : ℤ) },
  { k := 407, b := 715, Q := 733, N := 1,
    uLo :=
      0x3fffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x126fda9991e53a * radix256 +
           0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
         0x5fa31b2c9bde13cd70ea42306df8ae54d60011c5ad98157d1ddaa8f86783d97e) : ℤ),
    w1 :=
      (((0x1d38ca9c703b75 * radix256 +
           0x2967195122fc6dc1242628241bedfbefa0713977f8ba3910b163264feb0bfd24) * radix256 +
         0xdd8d02c6eff983a1fddfc9164d1dffb70da60c3c3e574f00d0040238e063f4ef) : ℤ),
    w2 :=
      (((0x2acf2950b2f37b * radix256 +
           0xee1952cf1fa9cbafafade6a1b56911e9b0a58277eca8c64138d793ebacae46cc) * radix256 +
         0xf28f35dd7d8d373eb3cf11cb817674cd91ebf04b50022a0cfb0af1a8439695b0) : ℤ),
    w3 :=
      (((0x33c24e1aa0d39d * radix256 +
           0xf3801ee705cb841486779af97fe743b0f329cfa45d585c3d2455ae8e2a08906d) * radix256 +
         0x8bed39f3ec9777d7cd8d502d09773ce60bc0c657dc305b38beeae688e8435da1) : ℤ),
    w4 :=
      (((0x126fda9991e53a * radix256 +
           0x8ceaf8247af7ac3590d5d2021fe1faa8d89aa07b075629c161aaa167501481c3) * radix256 +
         0x5fa31b2c9bde13cd70ea4230535f5f043c7622d48711b3b3041d670c95b74b24) : ℤ),
    q :=
      -(((0xac8f002de563a * radix256 +
            0x9c7c212ca804c18b93505621fc0c0146c7d698fcf1640f4f4fb884e89af77b61) * radix256 +
          0x7de9e79a541b6fd48cf5870fead206ca410458fd7680785061fe3804c6392060) : ℤ),
    nUb := (0x406f86aab1eb3d64d971324a07d59f6688b : ℤ) },
  { k := 408, b := 715, Q := 733, N := 1,
    uLo :=
      0x1fffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x10440830b963200 * radix256 +
            0x6b0b7dc18683970bafaa71c0b1f244de4bcce98d7f930a4db5152483e8bb3cf) * radix256 +
          0x49d7166e07d8b47f2ba36e861a0340f2b9d29020eed963bf8a8668929998c8f1) : ℤ),
    w1 :=
      -(((0x19c7d5a5d1cff72 * radix256 +
            0xaa538cbfc48a2b36433b2901d773491afecb5d6629212909cf777f93caade4fc) * radix256 +
          0x65ed366aac197d94668de7b0fba12192dd98c5a955d1d4bc0f4b94ac2ec6df82) : ℤ),
    w2 :=
      -(((0x25c4953735292f7 * radix256 +
            0xbed587eece9f02a8061b9602cc359662ba58dc775bf045f108befb9f29de67b3) * radix256 +
          0xf7b7e216a1cd2bf98faca69b5dff6842cd2387fa796482fce25142b7a3e20680) : ℤ),
    w3 :=
      -(((0x2da9ea6c220b68d * radix256 +
            0xe973b84e5d279321a693d3dceaecfeb1ab700c5d591bec82277f28a4615d1f95) * radix256 +
          0x9fc26748d28d49064eb68db8d422f4dd2f262bbc3578fb4326a88b0b7773b145) : ℤ),
    w4 :=
      -(((0x10440830b963200 * radix256 +
            0x6b0b7dc18683970bafaa71c0b1f244de4bcce98d7f930a4db5152483e8bb3cf) * radix256 +
          0x49d7166e07d8b47f2ba36e855e47d3c67604b4d03faf288f95b251d8614a02af) : ℤ),
    q :=
      (((0x983cd75186cd72 * radix256 +
           0xa3a2d4e3ac21f1c5884081e5cc5424cd1a0e8ecd5127f864f4262d4b8c22312d) * radix256 +
         0x1c161ffca440c9153aea7a545e4935c4eafb690df98ee5fad0da8530cf57967c) : ℤ),
    nUb := (0x418d5529ba0ab53413c21ccdfb20a780000 : ℤ) },
  { k := 409, b := 715, Q := 733, N := 1,
    uLo :=
      0xfffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x10440830b963200 * radix256 +
            0x6b0b7dc18683970bafaa71c0b1f244de4bcce98d7f930a4db5152483e8bb3cf) * radix256 +
          0x49d7166e07d8b47f2ba36e861a0340f2b9d29020eed963bf8a8668929998c8f1) : ℤ),
    w1 :=
      -(((0x19c7d5a5d1cff72 * radix256 +
            0xaa538cbfc48a2b36433b2901d773491afecb5d6629212909cf777f93caade4fc) * radix256 +
          0x65ed366aac197d94668de7b0fba12192dd98c5a955d1d4bc0f4b94ac2ec6df82) : ℤ),
    w2 :=
      -(((0x25c4953735292f7 * radix256 +
            0xbed587eece9f02a8061b9602cc359662ba58dc775bf045f108befb9f29de67b3) * radix256 +
          0xf7b7e216a1cd2bf98faca69b5dff6842cd2387fa796482fce25142b7a3e20680) : ℤ),
    w3 :=
      -(((0x2da9ea6c220b68d * radix256 +
            0xe973b84e5d279321a693d3dceaecfeb1ab700c5d591bec82277f28a4615d1f95) * radix256 +
          0x9fc26748d28d49064eb68db8d422f4dd2f262bbc3578fb4326a88b0b7773b145) : ℤ),
    w4 :=
      -(((0x10440830b963200 * radix256 +
            0x6b0b7dc18683970bafaa71c0b1f244de4bcce98d7f930a4db5152483e8bb3cf) * radix256 +
          0x49d7166e07d8b47f2ba36e85bc258a5c97eba27897444627901c5d357d7165d0) : ℤ),
    q :=
      (((0x983cd75186cd72 * radix256 +
           0xa3a2d4e3ac21f1c5884081e5cc5424cd1a0e8ecd5127f864f4262d4b8c22312d) * radix256 +
         0x1c161ffca440c9153aea79bffdd141c8a947bcf387d8c913a539e4024e6a39a8) : ℤ),
    nUb := (0x42af5f95df58c8d3520b3282ad4d629ca3a : ℤ) },
  { k := 410, b := 715, Q := 733, N := 1,
    uLo :=
      0x7ffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x4b65dd0db08de09 * radix256 +
           0xfc175981ca4e539aff3c472c2214cad5a8857b98f9daec56f75859b021fb38c1) * radix256 +
         0x41f4e9458d745629f4021e76d10cc772efbf7ff77211939226dc1a7fffb7f1d9) : ℤ),
    w1 :=
      (((0x7780bad5dee2899 * radix256 +
           0x4ddcd815a782b401c2f7e6234e82376ef7e49f104753d3a683c9b3d2a1492e77) * radix256 +
         0x7f8ec4ec2943a731c914fa19947b675bd305c9cd081575e946437dc02fde7113) : ℤ),
    w2 :=
      (((0xaf118a03dcb45eb * radix256 +
           0x32da3f69d01649f4bf6e89a052b26569e6a2dd5dcce81d37c0cefca9c2593b43) * radix256 +
         0xa8afbee665f8016e2ff461de4423a3bbcd244a77e7daf2478b1f4ce46f19ed9) : ℤ),
    w3 :=
      (((0xd3ab2e75133054d * radix256 +
           0xd469db5f99fd9d665c96518c3dc089d28fa36f396077d6d5c5be8bcbe69f84bf) * radix256 +
         0xc297e5b2065bf6265b7011690fd2f0d0a82c679638a484fd1cc1a6ddd537a54b) : ℤ),
    w4 :=
      (((0x4b65dd0db08de09 * radix256 +
           0xfc175981ca4e539aff3c472c2214cad5a8857b98f9daec56f75859b021fb38c1) * radix256 +
         0x41f4e9458d745629f4021e75f77f5fa5c641c3cd4dcb31ec67854e6a4a85bf14) : ℤ),
    q :=
      -(((0x2c1addc82e54a8f * radix256 +
            0x51c57e93dd346066c3bb9ef72c6d6c994f5f23774d78e74f8c715a227f4df5b6) * radix256 +
          0x3d99dba69bcf5107d512dcfd344796f3f5d598f15a180c9e274a61d1bbc15846) : ℤ),
    nUb := (0x43d5b34861af1ff0c8e051947be097e3620 : ℤ) },
  { k := 411, b := 715, Q := 733, N := 1,
    uLo :=
      0x3ffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x2518c112ff2e532 * radix256 +
           0xf6dba8615c89a816943d1253975b8dfff40b4a7f365661bcc5d74151a75b8c71) * radix256 +
         0x1c5a1301073dee0c416dd6f7cca4b884109f5de5df2218a977c471791be9bfe) : ℤ),
    w1 :=
      (((0x3acbffd0c690f32 * radix256 +
           0x4276377b9b983da5da9d8fef2356ecd5fe7d18661fe26104f4442c1947961ef5) * radix256 +
         0xe7429e333c326f10cb3117bd3dfd68139300d9c8fa8d29ba8d004834c328c14) : ℤ),
    w2 :=
      (((0x5622c7c6ddba4a0 * radix256 +
           0x2d07ec3dd82a06f5c735d3c54bee060f391d5739dab6d49a41fa156e169f9b0a) * radix256 +
         0x33447fce518cd9567ec4845338f02f3bb5583b74052acd349522de8cedb96ccd) : ℤ),
    w3 :=
      (((0x6824c27781fbf36 * radix256 +
           0x27b170082f23c67f6a334fc2e40721e4a088443a442809217fbab6818eadf3d7) * radix256 +
         0x20c13ed6648d751a5fcec46b2d107688feb9ebc1302eb2f91d3b5267cad91276) : ℤ),
    w4 :=
      (((0x2518c112ff2e532 * radix256 +
           0xf6dba8615c89a816943d1253975b8dfff40b4a7f365661bcc5d74151a75b8c71) * radix256 +
         0x1c5a1301073dee0c416dd6f47455ff71f5f201171d0c46a04f465cd62653d10) : ℤ),
    q :=
      -(((0x15b33ebdc7629ff * radix256 +
            0x4b9a8f1a3f0e958f46607d9b8bfb5ed60a71cde6e98bff482e6ceac7a03a9284) * radix256 +
          0xcae88b3234f4810489c3461c69aeca7618764df244eb065a63d61d8a5c97aaf) : ℤ),
    nUb := (0x45005dbc167fd363592841dfcea0c508d72 : ℤ) },
  { k := 412, b := 715, Q := 733, N := 1,
    uLo :=
      0x1ffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x8cc0367e087aec1 * radix256 +
            0xd0cdb6e1c6f3ee23f13f7b894ddd3d64c76e5b122f2ba615a2dbb891e28debf1) * radix256 +
          0xcd0c309bb08d5c5319e286ea5bb1d5f58d047aeda4cad4716ccb7acb98c808e) : ℤ),
    w1 :=
      -(((0xdf15b4c9a8bc2b5 * radix256 +
            0x3aa4272c9cdc3aa83f574edb532a63179634554b922cc3bf13181788eb700ff3) * radix256 +
          0xed339467a8e929d5c8f08b4283d99afd6fd5ef65932a756d41257600573a22d7) : ℤ),
    w2 :=
      -(((0x146d03515ad6116b * radix256 +
            0x41ffecded3c30eccdabb35d88df0f6e0701a4401940895b06f770093bbe15920) * radix256 +
          0xc674bb486ffba28cfe5588931ce401d10c0bff559eea0e0784cf8d6b7f2b943a) : ℤ),
    w3 :=
      -(((0x18b2335cadfddce4 * radix256 +
            0x4f19c91f101f963757d2a0a415d057ad58fd5563c6a6fc82b6c67a323f23a18a) * radix256 +
          0xe9188b93ca41cb7642d5fecf1c15d2c0d7bd2be136edd1a1d6483a9f9e7cfca8) : ℤ),
    w4 :=
      -(((0x8cc0367e087aec1 * radix256 +
            0xd0cdb6e1c6f3ee23f13f7b894ddd3d64c76e5b122f2ba615a2dbb891e28debf1) * radix256 +
          0xcd0c309bb08d5c5319e286e40335e09890c48ffe10b95fd3d45cb29fe950a4d) : ℤ),
    q :=
      (((0x52557e4ba0413f3 * radix256 +
           0x69d6704ad5e84c844e17d352054d25b2cec5fa3963011da9703c5ef708e22402) * radix256 +
         0xe062d15dede054109752637657af029ae6ff8c6242b20ca943ed38dccfae89a3) : ℤ),
    nUb := (0x462f6c8da80d01a439cc449973754d1b000 : ℤ) },
  { k := 413, b := 715, Q := 733, N := 1,
    uLo :=
      0xffffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x31412bdab8615c6 * radix256 +
           0x7d258cdd5852c895867a5f2b2162acf848426fbd707d4218cd52d9191a18c2b4) * radix256 +
         0xf9a48d32ee5729c8918d3e7f59b12e680b20efbd1242824957a166a48d29ebe5) : ℤ),
    w1 :=
      (((0x4e11104db027773 * radix256 +
           0x4aeb7667705412b830f2acf447d1ae49cfc7dd7a1e8b677f7ca2df4ecd2d5b05) * radix256 +
         0x415cf7dcf18a272e5f755751b5c356e381d6ec6c0e03c9642749fec5d509e340) : ℤ),
    w2 :=
      (((0x725d96cfd92040e * radix256 +
           0xc5ffdf0513840e9ce2684094ee2a9d9869a793126ec32aa2b34da1dce552e388) * radix256 +
         0xa0bf680a1eda69826e31c15edabea1ab27f48cbfbabec24541124a25c3565569) : ℤ),
    w3 :=
      (((0x8a466b4c108c9f0 * radix256 +
           0xb3d374b415c6993e30fc1ef4de39b7eed82190c2a58d594b182c1041adddf7e) * radix256 +
         0xe23274d65c9caf8f6091ff54ceb806f883ff33ab5ee0a9789b0145d13b25b99d) : ℤ),
    w4 :=
      (((0x31412bdab8615c6 * radix256 +
           0x7d258cdd5852c895867a5f2b2162acf848426fbd707d4218cd52d9191a18c2b4) * radix256 +
         0xf9a48d32ee5729c8918d3e7f47ed6250e41cff79b69acd83cac60591d0f0193e) : ℤ),
    q :=
      -(((0x1ccfe472f7c61ac * radix256 +
            0xcdc5e98a18014a22aa784dc9266f015187856dbcae0e2566af500635b3149850) * radix256 +
          0x47b86aaa0332fd65cde818eedb7ee2f4b7b2136758c899576f9450d9e4a1e340) : ℤ),
    nUb := (0x4762ed7bd4ef865ac9a3c540e2a32a9e009 : ℤ) },
  { k := 414, b := 715, Q := 733, N := 1,
    uLo :=
      0x7fffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x4acc5f4bab8e908 * radix256 +
           0x49cbd64f27d8f7eebb312b76d06232d03145b5c93df8442e0df41ea875e81e20) * radix256 +
         0xb06180c9f378762eca3c0b1be50e05616e4c29dbfa1afa0066777478c5e46033) : ℤ),
    w1 :=
      (((0x768d73b3e1ed2cb * radix256 +
           0xb21421424b94ad1ee8623d8d48230a4cc9aaa790d7d5153682c86b10c263a07a) * radix256 +
         0x8a5975543ab542f1f43a7dd65d0f2013cd4ea02db588e44640f966287143f2) : ℤ),
    w2 :=
      (((0xadad24bc14b2dd7 * radix256 +
           0xf3724066ebe670d3d10d01fb7ca844ee9bb3bf27d5d66e9ffbb29ae66c3722b7) * radix256 +
         0xb3c5a7674cd3084c1738aaabe6b42020d3d238a90fecf137f6ca4b761e7276d8) : ℤ),
    w3 :=
      (((0xd1fc46eec602f84 * radix256 +
           0x949ea873e974da8104ef0ded8e7af6d1657c07042b0aaf7bc2ad93df969775aa) * radix256 +
         0xbc3da424d8614a32d503f674d5914b67baea04bf6a4eb5900e5f298cbc0708a5) : ℤ),
    w4 :=
      (((0x4acc5f4bab8e908 * radix256 +
           0x49cbd64f27d8f7eebb312b76d06232d03145b5c93df8442e0df41ea875e81e20) * radix256 +
         0xb06180c9f378762eca3c0b1bd790dd01b7820792853417a0b4e503b60958144a) : ℤ),
    q :=
      -(((0x2bc11468365e9c3 * radix256 +
            0x68484af323bbb5302d31121677c0d77c9864f1c799dcd10874d44c684c7b8259) * radix256 +
          0x5028d8ab60c23f1427b82f77a23cf65395e2478e858c95706c462e13ead2f56d) : ℤ),
    nUb := (0x489aee67afed06641a91143722ea7e95a60 : ℤ) },
  { k := 415, b := 715, Q := 733, N := 1,
    uLo :=
      0x3fffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x5a9998fc1152720 * radix256 +
            0x4a28bad2a799916065e82c585bc907356173121d8c843e25662a049d2dc056d7) * radix256 +
          0xe51611bc0c29e3707a2ce2469aef1a821696869a1e9ddc53eeef95c02d634833) : ℤ),
    w1 :=
      -(((0x8f98fb81a3519b7 * radix256 +
            0xd98f9ea41013958f94a93925c8e070686e93e4657fb118c53d8ac2773b15322f) * radix256 +
          0xd47f055147dabd0fdee28403fed47d1a9360d4030bc682b816151844183b6f04) : ℤ),
    w2 :=
      -(((0xd25dddaa53cb398 * radix256 +
            0x3124fefd6da8d82686cc1a17cef50419d0bad595d753502e5bed49513e7d00e2) * radix256 +
          0x499d5f71f49b8036c1bc2acb5cc9019848e17d4c694bc7bb6e342e62b2c9bacc) : ℤ),
    w3 :=
      -(((0xfe58a90e247ebf7 * radix256 +
            0x39d94dad09bbc34e3d3ff39f1e72dd5aa9ae0690ad7e69026ee5079b8ceb376a) * radix256 +
          0x180b9cf7ce49408097d1f8e9fec60f645ac2170aec758130eb4696f2552b62b0) : ℤ),
    w4 :=
      -(((0x5a9998fc1152720 * radix256 +
            0x4a28bad2a799916065e82c585bc907356173121d8c843e25662a049d2dc056d7) * radix256 +
          0xe51611bc0c29e3707a2ce24692c3c5e57ced45b8eb93db175e82bbf88475527a) : ℤ),
    q :=
      (((0x34ff628591ff297 * radix256 +
           0x8f66e3d1687a042f2ec10ccd6d1769330d20d247f32cda9fd760bdda0d54db57) * radix256 +
         0xef68f3953bb0d99f64b5a1ca8f13c7082f9f8dc2889ea4afa1473bb23a6e405e) : ℤ),
    nUb := (0x49d77d54e01d81bfc6c4135505085617531 : ℤ) },
  { k := 416, b := 715, Q := 733, N := 1,
    uLo :=
      0x1fffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x503c4816beeabf1 * radix256 +
           0x30f85d94c6e037d0f120478676e13182a10be353709c7db881f9bcef441e85d7) * radix256 +
         0x86ae893dc3a5600811c07e658289d1976614a70a0bf12af0f8de280676df16ad) : ℤ),
    w1 :=
      (((0x7f2b937a58c5446 * radix256 +
           0x131588ba96abaa357583a0c9bc6d32dc8980868aa6f2b8de1ef11f6afddccb85) * radix256 +
         0xba05df83f1831d2d10152516e6ccfb89a62eae7fe8875c56a3043f0a1d0ca092) : ℤ),
    w2 :=
      (((0xba4d0e921f2cfde * radix256 +
           0xfc6aa056877bd21ae27e716aa014b5ada27401e0ff24ef19874cd3e5895a2ded) * radix256 +
         0xe9fb2187e3c67996e7b9b9823c5f35eb11239a396863738dfd5ed9ce3c29d4f6) : ℤ),
    w3 :=
      (((0xe13fdc53089874a * radix256 +
           0x103e89b52e78de4cf2782185ab3ffcbce0e65403fa479cbe8628b5edc79ffa19) * radix256 +
         0xf54846b47ede55db9b58bc32cab4b642cd102d3eed2978c7d3221410234c4a68) : ℤ),
    w4 :=
      (((0x503c4816beeabf1 * radix256 +
           0x30f85d94c6e037d0f120478676e13182a10be353709c7db881f9bcef441e85d7) * radix256 +
         0x86ae893dc3a5600811c07e657eebc6b134dd4fafd79a350d96880a5815db30f6) : ℤ),
    q :=
      -(((0x2eef4b6399da854 * radix256 +
            0xe21d2b25cfcb726484635943458c0159e874a33736563b259cf7627bb9be45ae) * radix256 +
          0x335756462dddbd24fe54a6b73ca41be91c86d8e31a702fd2e5f80d1fbf79bb45) : ℤ),
    nUb := (0x4b18a869e1609ccba117bcdb6e200000000 : ℤ) },
  { k := 417, b := 715, Q := 733, N := 1,
    uLo :=
      0xfffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000000000000 * radix256 +
        0x3,
    w0 :=
      (((0x1c3bbefa98bfa81 * radix256 +
           0x433f3fe1b19d8a76b709245724d058549a8c15b71de447dbd34b70847f9f9313) * radix256 +
         0x7e4a7b365b07dc71c39cd17400f94563b3d925c532e875bca9257aef7ca0df25) : ℤ),
    w1 :=
      (((0x2cbfb4d62612fb1 * radix256 +
           0xbf4ce5fe5309167f685a7e035ad124503df2c4bbd32497c4c8d511ae20c29d99) * radix256 +
         0xaef4a0fe39a43406a10c7a01b9b77e0d48094a76f42db9382e267a9f4b04b9ff) : ℤ),
    w2 :=
      (((0x418e4e7882cff42 * radix256 +
           0xdc8b045e80258bdbd71060b4d2ab45a16a076f9270e353d0455425723886296e) * radix256 +
         0xfcf6dd7b46f6e1298cd9517872b683c581f20f6b84b953dcc65b2d37c324a83a) : ℤ),
    w3 :=
      (((0x4f42d92cd2f329e * radix256 +
           0x4d55b89aa41598558776d726e0bad322bdf94604227b9801f0953d42d9f8cf25) * radix256 +
         0x679388d0c3c4c5d9c32dfbe2c3073821277a105d266ba12628ffb21ecd7abe42) : ℤ),
    w4 :=
      (((0x1c3bbefa98bfa81 * radix256 +
           0x433f3fe1b19d8a76b709245724d058549a8c15b71de447dbd34b70847f9f9313) * radix256 +
         0x7e4a7b365b07dc71c39cd174005657a7f9b1a0a575461723d64a291607ada49d) : ℤ),
    q :=
      -(((0x1083f5db8d53530 * radix256 +
            0x7c0da61ca16b8c08b15159ac3600cbfba366af04b5404fe8f589a129a1230a86) * radix256 +
          0x30aa25c7de9c5794dd6fa88ec0a74cbdc6de7170ec467db1104193ebe85ea9cf) : ℤ),
    nUb := (0x4c5e7df04522d237d17f6d18688f4c69fc0 : ℤ) },
  { k := 418, b := 715, Q := 733, N := 1,
    uLo :=
      0x7ffffffffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000000000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1c3bbefa98bfa81 * radix256 +
            0x433f3fe1b19d8a76b709245724d058549a8c15b71de447dbd34b70847f9f9313) * radix256 +
          0x7e4a7b365b07dc71c39cd17400f94563b3d925c532e875bca9257aef7ca0df25) : ℤ),
    w1 :=
      -(((0x2cbfb4d62612fb1 * radix256 +
            0xbf4ce5fe5309167f685a7e035ad124503df2c4bbd32497c4c8d511ae20c29d99) * radix256 +
          0xaef4a0fe39a43406a10c7a01b9b77e0d48094a76f42db9382e267a9f4b04b9ff) : ℤ),
    w2 :=
      -(((0x418e4e7882cff42 * radix256 +
            0xdc8b045e80258bdbd71060b4d2ab45a16a076f9270e353d0455425723886296e) * radix256 +
          0xfcf6dd7b46f6e1298cd9517872b683c581f20f6b84b953dcc65b2d37c324a83a) : ℤ),
    w3 :=
      -(((0x4f42d92cd2f329e * radix256 +
            0x4d55b89aa41598558776d726e0bad322bdf94604227b9801f0953d42d9f8cf25) * radix256 +
          0x679388d0c3c4c5d9c32dfbe2c3073821277a105d266ba12628ffb21ecd7abe42) : ℤ),
    w4 :=
      -(((0x1c3bbefa98bfa81 * radix256 +
            0x433f3fe1b19d8a76b709245724d058549a8c15b71de447dbd34b70847f9f9313) * radix256 +
          0x7e4a7b365b07dc71c39cd17400a7ce85d6c56335541746703fb7d202c22741e1) : ℤ),
    q :=
      (((0x1083f5db8d53530 * radix256 +
           0x7c0da61ca16b8c08b15159ac3600cbfba366af04b5404fe8f589a129a1230a86) * radix256 +
         0x30aa25c7de9c5794dd6fa88e3d0439918a9b0da135970fe2b40ef2ba95dadf99) : ℤ),
    nUb := (0x4da90c54f372bf1cee78d71bb2b10f7e1a0 : ℤ) }
]

private lemma certs_389_418_ok :
    checkFiveDBatch 389 418 certs_389_418 = true := by
  decide +kernel

/-- For $389 \le k \le 418$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_389_to_418_le_620 {k n : ℕ} (hk_lo : 389 ≤ k) (hk_hi : k ≤ 418)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 389 418 certs_389_418
    certs_389_418_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
