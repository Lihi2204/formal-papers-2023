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
# Certified 5D LLL Bounds ($n \le 620$) for $449 \le k \le 478$

Verifies 5-dimensional inhomogeneous LLL certificates for $449 \le k \le 478$ using
`checkFiveDBatch` and `smallK_range_le_620_of_batch` from `SmallKBatch.lean`.
-/

public section

namespace Papers.arxiv_2311_13047

private def certs_449_478 : List FiveDCert := [
  { k := 449, b := 720, Q := 738, N := 1,
    uLo :=
      0x1ffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000000 * radix256 +
        0x3,
    w0 :=
      (((0x34a6f199e239f969 * radix256 +
           0x824b450f5773f8d2a37c01a3ca55bbb17a3e17f20b5eccebb4e0fc6ee0f7adb) * radix256 +
         0x91dd59d4c832f55f0f6dcf8f65f043cb0b24186c6b01c23cb50a2aaf19befb43) : ℤ),
    w1 :=
      (((0x53739ed287d09da0 * radix256 +
           0x305a26c4c4b711492d53a2d423422738411979c94870576d029521e01cc03cc2) * radix256 +
         0x6cdaf8e9fb80c5e0f09ae4516b052a4d9200da584a0db02b73997272a65f03e9) : ℤ),
    w2 :=
      (((0x7a41236096cf7b6c * radix256 +
           0xd868147988fc9e314d6b2aa5f2f90cfce28efe59a0fdfa3c8ef49c87d3718354) * radix256 +
         0xe2875f23c12fa3b0b2777ea39cd9f62166768a73b685c4d04a3381a0df916bc0) : ℤ),
    w3 :=
      (((0x93d02dd9077994f5 * radix256 +
           0xd44af02fa6d7c76853dcd896a8276057a7aa335689cba58615870fc7290e2dfc) * radix256 +
         0x61a22db24f5d0efe6db8f78a9c5d068b4ed4bc4e8348af565a710b5a372813a0) : ℤ),
    w4 :=
      (((0x34a6f199e239f969 * radix256 +
           0x824b450f5773f8d2a37c01a3ca55bbb17a3e17f20b5eccebb4e0fc6ee0f7adb) * radix256 +
         0x91dd59d4c832f55f0f6dcf8f65f043caf826981567eec54bc979ce4cd0a72b50) : ℤ),
    q :=
      -(((0x1eccad38a596a437 * radix256 +
            0x28357273cf3fd1bc031be2b9e69ccb7d2975984a27ba6a9e474712192eb0c1e6) * radix256 +
          0xdafd9f15334dd081e12d14c20514e6a3a92b59bd3c2d4249c11b23406a2c31f7) : ℤ),
    nUb := (0x85b64b0b05aeeb2ff5fe618eaf02daf6656 : ℤ) },
  { k := 450, b := 720, Q := 738, N := 1,
    uLo :=
      0xffffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000000 * radix256 +
        0x3,
    w0 :=
      (((0x47f9a55b7d2378c2 * radix256 +
           0x2bd854a37a00247677836a863d287cd3af7e12d44a0001f4585fdccd45195708) * radix256 +
         0x827f3125d5902239633ee56000f8bf17c971bd346c918c3fb4b30d0f974cf8b3) : ℤ),
    w1 :=
      (((0x7213f53569c62aac * radix256 +
           0xad9435d93fc1e3caa81b559ed057698638560a84ddc31ab43f35606783057392) * radix256 +
         0xd544b8036709a15b84c44a2396fb5b17f53ccb589dfd61c949b6774bc7917b5d) : ℤ),
    w2 :=
      (((0xa71f0662cacb15bf * radix256 +
           0xd5a97ed6e11223d13446f00a992e605ef96e36d505716d5fc38b6e426eb6fbd9) * radix256 +
         0xda94783df34f7b159fb898525a14391913b17d5a6fb75f726e286a39072406cf) : ℤ),
    w3 :=
      (((0xca0f53e9c8310d9f * radix256 +
           0xecff7c5328459d04eb3cb75058bfda34f3c647de8e31f740d97d3aba704b44ae) * radix256 +
         0x78f233bb9580dcb7860641d657fc655aea3e2df9520c564145f3b905e8a41d7c) : ℤ),
    w4 :=
      (((0x47f9a55b7d2378c2 * radix256 +
           0x2bd854a37a00247677836a863d287cd3af7e12d44a0001f4585fdccd45195708) * radix256 +
         0x827f3125d5902239633ee56000f8bf17bc76ea637de5e52752ac1c3345f9a2f9) : ℤ),
    q :=
      -(((0x2a1a4fd9eca2b1ea * radix256 +
            0x81bbe135c5c1bf543097eb18932eecb288d7f7b093c318bfe6d5839a3dec1c8a) * radix256 +
          0x52c586dd91797f22218564c396029c16de68602ae397088255d1462bbc541641) : ℤ),
    nUb := (0x87cf8777c1ad928c2be5a3bc618d7adf204 : ℤ) },
  { k := 451, b := 720, Q := 738, N := 1,
    uLo :=
      0x7fffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000000 * radix256 +
        0x3,
    w0 :=
      (((0x49e714302c61b402 * radix256 +
           0x72e7e20874d4b4346113ff7bb8c4d73a97fadf2a9541ac02a253cad2f78ab50c) * radix256 +
         0x4c52462fd8464d9664ef57a0694ba5fc40d81303630a96dba5e584594c727288) : ℤ),
    w1 :=
      (((0x752207d18f8bbd67 * radix256 +
           0xbbcfcff71f38b3c404eb58d2597bb023a3c365b5c830f0e98fb6029c7b1f2c52) * radix256 +
         0x355a7cb2466b85ed69cff5adb2adfd4e63658bd8a1a52da115e6d98c5261518b) : ℤ),
    w2 :=
      (((0xab98bda0c80ab1b0 * radix256 +
           0xbb3a472f02109bb5b0b7ca4cedd62d38b97062e4ccf4f1874a633038879aa553) * radix256 +
         0x51263c29e41bf5037ff6cff709941b7547ec7725c03b19d1acea52b3c7c1719c) : ℤ),
    w3 :=
      (((0xcf7891b460ddb526 * radix256 +
           0xba104bd73723a25467602b61fbf670fd1550b668b1aae0ba57f4e1cd00032b3) * radix256 +
         0x72026175a9f7a2b8f9e4d15c7ad8e46ca754ee3dfa0edd5b9a233faf9162463f) : ℤ),
    w4 :=
      (((0x49e714302c61b402 * radix256 +
           0x72e7e20874d4b4346113ff7bb8c4d73a97fadf2a9541ac02a253cad2f78ab50c) * radix256 +
         0x4c52462fd8464d9664ef57a0694ba5fc3a2e2ba21bc63744a99a3ff9aeb4a5da) : ℤ),
    q :=
      -(((0x2b3af3a1632a0965 * radix256 +
            0x48e7edeeaa63ff8fa3d75956a0b6d8e90bc8868b32ef44e6ed6237c983947745) * radix256 +
          0xe90836826e25385704e09e0d4962575dd053a7fd7b1a1eb8f1407f717b3e42a2) : ℤ),
    nUb := (0x89eff9ef4cdd96216d2ea6e1ef4bf9de8c8 : ℤ) },
  { k := 452, b := 720, Q := 738, N := 1,
    uLo :=
      0x3fffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000000 * radix256 +
        0x3,
    w0 :=
      (((0x197899c8085aed02 * radix256 +
           0x5d900a45c0da71ba33bfc1a0cd96f968f34403b4e02099774760e8c138decb60) * radix256 +
         0xb029f08d8f5a11e9faab724854e772f84462359a56f7675389256c8f716d00e1) : ℤ),
    w1 :=
      (((0x285ee858cfc5429f * radix256 +
           0xc070ab6f34b178faeca50e33ca299037c5c972e86ecb4d23875330bb7ea8f575) * radix256 +
         0xb96ace9d46d248298516c76faabd145f6fe2ad0c01b57fb3ef279109660d150a) : ℤ),
    w2 :=
      (((0x3b245db0e7f2e7ba * radix256 +
           0xe77fe0b72cf09f62a87e8e22bfcd22fc795636be0d336516f1f5a2a07cd0f33e) * radix256 +
         0x3131f5f87c7a5cedd7c50d1f08edf5e71144053c354175b363aee2e4985fe332) : ℤ),
    w3 :=
      (((0x4781a3f766c39a1f * radix256 +
           0xe8457976f15df4ca0cb77219bc14f4fb361afbb478e4b94a27ed76827eb37a05) * radix256 +
         0xe52b580d4e7692f9a4425ca91db6ad04a4787a35b09c9b57eac3b08f9b3a3a64) : ℤ),
    w4 :=
      (((0x197899c8085aed02 * radix256 +
           0x5d900a45c0da71ba33bfc1a0cd96f968f34403b4e02099774760e8c138decb60) * radix256 +
         0xb029f08d8f5a11e9faab724854e772f8433c3bb24a1b41a79be234a9b82470ff) : ℤ),
    q :=
      -(((0xee64e90c76a559d * radix256 +
            0x62e0a12973d70740b8e54c92fc9296ced2856f338eaab3ac3ff247fa45ca2a15) * radix256 +
          0x940de0fb778363f8a6b552755d5a1692fdfc360416eeeb37c6953a7bdbf7a22) : ℤ),
    nUb := (0x8c17b70bfd6eaed7da52e96ad51e828e200 : ℤ) },
  { k := 453, b := 720, Q := 738, N := 1,
    uLo :=
      0x1fffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000000 * radix256 +
        0x3,
    w0 :=
      -(((0x4174ec78ddd75e0f * radix256 +
            0x18d282b189ed734cbf8e3562c7a6a3d36786a3582cfeff1713042d1855db5ba3) * radix256 +
          0xdbadd61a5acc968a7d9084306dc90bfa57cfc997200a3d70d8758fa860c4b162) : ℤ),
    w1 :=
      -(((0x67bf1881450d850b * radix256 +
            0x59e34045128a16727a396f36b30832fa8370629da7b610242574810a3fb7b045) * radix256 +
          0xed23acdbc9e31ad15ca927f2ce62a1e7c64eb943df1a2d7116dcd5d6beb79229) : ℤ),
    w2 :=
      -(((0x97fc5f3946064644 * radix256 +
            0x20d1f414f9d7a850ddf6081428c3f70963e7bc902493ad7265ee03ce1ac45ea5) * radix256 +
          0x55f80bc6eab138af9de8c3940b87129539c227f1893b59309d8c724bd0cccbd2) : ℤ),
    w3 :=
      -(((0xb7c2a1dd394b53b6 * radix256 +
            0x5beb475a81c7970f2eac922c46ea3db444f0ff1d7ac105b1b67cdfe703713991) * radix256 +
          0xcf6c8fbbd422cfcce7ae3227ddcbfd936b1ac4369cc0e8f618c5a703337dbfde) : ℤ),
    w4 :=
      -(((0x4174ec78ddd75e0f * radix256 +
            0x18d282b189ed734cbf8e3562c7a6a3d36786a3582cfeff1713042d1855db5ba3) * radix256 +
          0xdbadd61a5acc968a7d9084306dc90bfa56560d113c9e5d97aa3a0d938d607003) : ℤ),
    q :=
      (((0x264a2c08673626fc * radix256 +
           0x4110bd93889ca325baab39d3eb618f271be9bf457ab7110d127053f1e9dc54a2) * radix256 +
         0x1175d6c16f168446df18a3c2609995f00778260a6fa200fef7299ad7d670a004) : ℤ),
    nUb := (0x8e46d397263902afe03b2d797dcbdf30eb3 : ℤ) },
  { k := 454, b := 720, Q := 738, N := 1,
    uLo :=
      0xfffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000000 * radix256 +
        0x3,
    w0 :=
      (((0x2ef43344957d785b * radix256 +
           0xddb10d808be714f5452ff600a9b8ded0b3a71e7f82654c1d6167e5e5b90a1b92) * radix256 +
         0x6e7116ba025ae053ad67081776c9733510ae664133065e5c0f105c0eca2b50a9) : ℤ),
    w1 :=
      (((0x4a6b911163b4c63e * radix256 +
           0xc9bf26499bcfb0fcd31ac49fab3b7a784fe7c5cefb6043092516710840abf81b) * radix256 +
         0xd1e3b4c2fda7c059e273d98c2039e2266ad5a3ca4206e89453e4d7a90b6aa6d4) : ℤ),
    w2 :=
      (((0x6d060a6b7380f21e * radix256 +
           0xeb974955039e89c827e2204865b42bd6f9ebd19c7750290691a5a3f3918c7455) * radix256 +
         0x3598ff4987219e0dbd72c2fea4154bced34cff42393942d81444b326fc02fef6) : ℤ),
    w3 :=
      (((0x83d0f7e7ac216f62 * radix256 +
           0xba23a0cb3004a3cb9da12cebb89557582029997fb02044c25cf09a5f24f68960) * radix256 +
         0xdacc71c6a7077fbaf3291b3aaf24636cdef977c278816a53c67d6d41636b7c01) : ℤ),
    w4 :=
      (((0x2ef43344957d785b * radix256 +
           0xddb10d808be714f5452ff600a9b8ded0b3a71e7f82654c1d6167e5e5b90a1b92) * radix256 +
         0x6e7116ba025ae053ad67081776c973351026eb49be3323e0ed4e8a8d1b0d6a72) : ℤ),
    q :=
      -(((0x1b775dccce374de2 * radix256 +
            0xec0e18c90fe89c078deace9f01829ba79c40a74f78faf6ebc3ae8b2287a1dc89) * radix256 +
          0x63729e08fb4ce006350cd174a9706ef2492f31762d02b8217e747412e2552d35) : ℤ),
    nUb := (0x907d648966edeb1abc208d4a988c7aa1f2c : ℤ) },
  { k := 455, b := 720, Q := 738, N := 1,
    uLo :=
      0x7ffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000000 * radix256 +
        0x3,
    w0 :=
      -(((0x16840b80eb484fb9 * radix256 +
            0xee4275c170b416b0637731ec4aacfb67112489c87aa90c9b544af0692d9b2f2e) * radix256 +
          0x54bb72bd02375b3880f1b7c719b1f35a6cd3474aa4ddc4fb6dc5f5194fb8bee5) : ℤ),
    w1 :=
      -(((0x23afcb8a17a1d98d * radix256 +
            0x5d30aef297426562624e023601fc4550a9a518ebb2c08ba9c0ba6f0a071477f4) * radix256 +
          0x6552dbf942ef4d55808c1e0bdb4f06ce5e88370745e3f5024972af55a439e9b0) : ℤ),
    w2 :=
      -(((0x3447b2a80ec5380d * radix256 +
            0x1739a67189edba4ce7d0565f2f236631ecf981a97c509e436465cf578a5677be) * radix256 +
          0x5c7b6828bb7a68de02470d6c4fcc42684a8d1fed91c0b326f9c1699431a2c44a) : ℤ),
    w3 :=
      -(((0x3f35b84ccad242d9 * radix256 +
            0x15d5a4804d3eb1aad47caab865eabf823ffa0f4fb4b9594be6aafc0c26071b6c) * radix256 +
          0x811628c9e58372f0df4fa9b7c1bb050e5cb281aa0ebaebf818ff6cd275c11ab0) : ℤ),
    w4 :=
      -(((0x16840b80eb484fb9 * radix256 +
            0xee4275c170b416b0637731ec4aacfb67112489c87aa90c9b544af0692d9b2f2e) * radix256 +
          0x54bb72bd02375b3880f1b7c719b1f35a6cb2cb8854208852b294572d6ed75c4f) : ℤ),
    q :=
      (((0xd2bc0092c5989d3 * radix256 +
           0x6eee3931268e4eb1fed6d049b74f49e998808f2338177f0e6c6f7ea0d97948c6) * radix256 +
         0x1097693c40b7f21cff9a6644c19d13742b251aaa0fa37261dc134d52a3097d5c) : ℤ),
    nUb := (0x92bb7f0afca3c4a45954829e2fd1a38eaff : ℤ) },
  { k := 456, b := 720, Q := 738, N := 1,
    uLo :=
      0x3ffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000000 * radix256 +
        0x3,
    w0 :=
      (((0x16840b80eb484fb9 * radix256 +
           0xee4275c170b416b0637731ec4aacfb67112489c87aa90c9b544af0692d9b2f2e) * radix256 +
         0x54bb72bd02375b3880f1b7c719b1f35a6cd3474aa4ddc4fb6dc5f5194fb8bee5) : ℤ),
    w1 :=
      (((0x23afcb8a17a1d98d * radix256 +
           0x5d30aef297426562624e023601fc4550a9a518ebb2c08ba9c0ba6f0a071477f4) * radix256 +
         0x6552dbf942ef4d55808c1e0bdb4f06ce5e88370745e3f5024972af55a439e9b0) : ℤ),
    w2 :=
      (((0x3447b2a80ec5380d * radix256 +
           0x1739a67189edba4ce7d0565f2f236631ecf981a97c509e436465cf578a5677be) * radix256 +
         0x5c7b6828bb7a68de02470d6c4fcc42684a8d1fed91c0b326f9c1699431a2c44a) : ℤ),
    w3 :=
      (((0x3f35b84ccad242d9 * radix256 +
           0x15d5a4804d3eb1aad47caab865eabf823ffa0f4fb4b9594be6aafc0c26071b6c) * radix256 +
         0x811628c9e58372f0df4fa9b7c1bb050e5cb281aa0ebaebf818ff6cd275c11ab0) : ℤ),
    w4 :=
      (((0x16840b80eb484fb9 * radix256 +
           0xee4275c170b416b0637731ec4aacfb67112489c87aa90c9b544af0692d9b2f2e) * radix256 +
         0x54bb72bd02375b3880f1b7c719b1f35a6cc309697c7f26a7102d26235f480d9a) : ℤ),
    q :=
      -(((0xd2bc0092c5989d3 * radix256 +
            0x6eee3931268e4eb1fed6d049b74f49e998808f2338177f0e6c6f7ea0d97948c6) * radix256 +
          0x1097693c40b7f21cff9a6644c19d13740e7d431480b36f88b978d2bd6c36055f) : ℤ),
    nUb := (0x9501387412bcfb7e01c5e99e04ace290000 : ℤ) },
  { k := 457, b := 720, Q := 738, N := 1,
    uLo :=
      0x1ffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000000 * radix256 +
        0x3,
    w0 :=
      -(((0x1cd3a1796e0919be * radix256 +
            0x7d720c532c3aab4844da554459e00ed151c138349f14fcfd65c505823fec657f) * radix256 +
          0x641cbe09249780417272bb32be8d59088f3ccd3b9e466009fe6cbdfa7fa5d963) : ℤ),
    w1 :=
      -(((0x2db070223c07dd44 * radix256 +
            0xb5fa56879cce4219b223ae28cefc029deec2430135ce63b4ae58bd37cc48ae3d) * radix256 +
          0xb760e1b59243ac59ceebf5e7ee6b4e1ca61668e832b72cb9e550fe39cbfa0477) : ℤ),
    w2 :=
      -(((0x42eef8d44dcd0328 * radix256 +
            0x6820607ba2f3e5bae37c3af99984044ddef4fcf073608a8a20da95605313ee27) * radix256 +
          0xc74bb798a0796453e3a602b3c0bf8df4a5a55f2c4e9c148bb838a4684aaa1653) : ℤ),
    w3 :=
      -(((0x50ed3e23daa1f585 * radix256 +
            0x344b751e3efc1d116efc73603c0df2ae2c0552c065992ae178ed20932c732de6) * radix256 +
          0x3ac7d2237f7f378d3ca0ae4f79fa3697bbd8c3d732dc712cfa34d18dd41ea3d7) : ℤ),
    w4 :=
      -(((0x1cd3a1796e0919be * radix256 +
            0x7d720c532c3aab4844da554459e00ed151c138349f14fcfd65c505823fec657f) * radix256 +
          0x641cbe09249780417272bb32be8d59088f326797fd4e45ef3db6c6a97546f1f2) : ℤ),
    q :=
      (((0x10dccea8cdfec386 * radix256 +
           0x38884a34709396d16d4958e4751bf3cc9d010acc96b966b74893b7b58c5c48be) * radix256 +
         0x534423ac6dac2c185c793ab52fddf5142950ca492269d4337f677ed8623737c5) : ℤ),
    nUb := (0x974ea64d142a88795a1907b8b33b33b3cf9 : ℤ) },
  { k := 458, b := 720, Q := 738, N := 1,
    uLo :=
      0xffffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000000 * radix256 +
        0x3,
    w0 :=
      -(((0x42e3d7e78498b1e3 * radix256 +
            0x378862c14acec546526736de3f90d13934a5cce95ee02fb6789644c5ff15388c) * radix256 +
          0xcaa67255f21ddaff49d434919409658a6ba2898c7e0e61c21a386f374443b705) : ℤ),
    w1 :=
      -(((0x6a04a64d7cdf0c8c * radix256 +
            0x400f22f90d5bf95931394ef81097b589afcb9ebed8d9faffa8d87a925ad460da) * radix256 +
          0xe3dbc3239d8b5952c522b8f6a875071b4ebd3f6459dcdbe74c06ca0961adae22) : ℤ),
    w2 :=
      -(((0x9b50554155e9dfac * radix256 +
            0xe44e77678017d97ac0b24160fb0d78e7a98db4790c11e665cbf8f1497427d4b6) * radix256 +
          0x6f6f9e6efe8373c3f0e51102bedbe3a48ff0c27a8cde1b7ed15453d0ea598891) : ℤ),
    w3 :=
      -(((0xbbc8b4bb96acc56b * radix256 +
            0x1978eb3739de7ee09c49bbf7da2363139aa5db4920c7e51e77e1e7b0d8489aea) * radix256 +
          0x4c68e99f292ada874b82bc030e612dd65ce69969c3f52c6793b83464f478e2b0) : ℤ),
    w4 :=
      -(((0x42e3d7e78498b1e3 * radix256 +
            0x378862c14acec546526736de3f90d13934a5cce95ee02fb6789644c5ff15388c) * radix256 +
          0xcaa67255f21ddaff49d434919409658a6b96797d01c84aca237059fad217c93f) : ℤ),
    q :=
      (((0x2720ce65f8465aa9 * radix256 +
           0x886c037c28d3412ded21819d106e4507b25d1d579f9cb49304235cc5bbf284e) * radix256 +
         0x193550cdab6d7e537b4e8465146ba190f8934c12b9e55c2cc946d214004585e0) : ℤ),
    nUb := (0x99a3de4efd0a120322289ee92477f409cb4 : ℤ) },
  { k := 459, b := 720, Q := 738, N := 1,
    uLo :=
      0x7fffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800000 * radix256 +
        0x3,
    w0 :=
      (((0x712abdb577e22d75 * radix256 +
           0x61066d710e46346aa871414936b589fc097d616fc89a279db35b037a554c9df5) * radix256 +
         0xa1fe0c7d7993082dd9dd01adf2b786754a88702b0bffeb95a99cfe9bd08c592e) : ℤ),
    w1 :=
      (((0xb35d89c657df24d1 * radix256 +
           0x111515e6053f9815d720513c2a81f6df730cce5d077fbdfa4045dbec1620fe9a) * radix256 +
         0x860b8ce1ae00e9a71abcb0b9a96d2f0c92da79f4bed464cfe3d002c597edf63f) : ℤ),
    w2 :=
      (((0x106c3fa424e5bae44 * radix256 +
           0x7dbb6d9b5946424307e11d593f2394de17df2a43c6c1f46af0dda82e053a834b) * radix256 +
         0x59405e4013743987024a468432512022c3409f9fab51886f37952b995be6545) : ℤ),
    w3 :=
      (((0x13db3270920db69b4 * radix256 +
           0x5dea59543edf64344b13af47bca7435bc24205f82b815d276dd2e33ed071e517) * radix256 +
         0x155325970dd04e16e51c2f25ff6e166e5f75b846ce5f90a1c0dbeb0cd4dac461) : ℤ),
    w4 :=
      (((0x712abdb577e22d75 * radix256 +
           0x61066d710e46346aa871414936b589fc097d616fc89a279db35b037a554c9df5) * radix256 +
         0xa1fe0c7d7993082dd9dd01adf2b786754a7e3bebef8e8d2b49b67c5c7ae93b7d) : ℤ),
    q :=
      -(((0x4232cc10dffcf75b * radix256 +
            0xb00ea874f6f963ab2eaf0ff2f3cc6ce3698f6ced3ee5965c8cead871c0d460a4) * radix256 +
          0xe40d8064346de17940dfaf0bb6b5a8975a85e7b3c5103afbf764b1248b05e97a) : ℤ),
    nUb := (0x9c00f663ac9fe4ad32c615e1d1db53c561a : ℤ) },
  { k := 460, b := 720, Q := 738, N := 1,
    uLo :=
      0x3fffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400000 * radix256 +
        0x3,
    w0 :=
      -(((0xa4f3236f5b64fcd * radix256 +
            0x1200a7f3d414d95e24d0dada92726a911b243fb468ad91e3d1869bbfcedfa0e0) * radix256 +
          0xa81a0a1be81c9566ce2308c83e449eacf1c9107ec6a4143c8f053068e89b665a) : ℤ),
    w1 :=
      -(((0x105706e4fcd1c212 * radix256 +
            0x8ef3668dc9ce69bdcdc91cfb7fea4c800feb62493083065573c187491bd35bf8) * radix256 +
          0x73f829a3df230fa61a013e0fe6be86b50db35a00dcf6c70d3a4b14daf5458f3) : ℤ),
    w2 :=
      -(((0x17f00610a074d8fc * radix256 +
            0xfaf5b2c716e5186734db4eadb67eb77f86581d779a3e620ee551f2b31f2d76fe) * radix256 +
          0xc9d4346018ef3f61a2c9ee44ef41aa355f67dfb061c64a8b94eadb8b38804a3d) : ℤ),
    w3 :=
      -(((0x1cf12909c1aba726 * radix256 +
            0xfd5c04684fb8d0ec56e6b823cb8aadec253f88017da74a30e4fa68cf3e1c4c05) * radix256 +
          0x735fff86dc44e0846d3ba4138564b4cec120016a0a41ceeb3eb2f4555f0ac300) : ℤ),
    w4 :=
      -(((0xa4f3236f5b64fcd * radix256 +
            0x1200a7f3d414d95e24d0dada92726a911b243fb468ad91e3d1869bbfcedfa0e0) * radix256 +
          0xa81a0a1be81c9566ce2308c83e449eacf1c899825597d32723a7f7a088a629a7) : ℤ),
    q :=
      (((0x607d4ae071b7245 * radix256 +
           0x7cf2be99f5b9905fa8f84220ed77e1eef4c72294c7d57471a23aeb894cf3bb17) * radix256 +
         0x5f25787e55d59b93937d0b18c02749be5fe6dd1a0c13b2d48af2af1da8d0769b) : ℤ),
    nUb := (0x9e6604a637acf6d7318ebd935f281d87600 : ℤ) },
  { k := 461, b := 720, Q := 738, N := 1,
    uLo :=
      0x1fffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200000 * radix256 +
        0x3,
    w0 :=
      (((0x4f5f853dd3c31f26 * radix256 +
           0x1768c5d694a3c9e53f617596a10070b68d17e663300a27f9f6af9c37c4d97f17) * radix256 +
         0xb5dd07de7f039c501bf390225921a60fa52996a96c2790ab1ebd269cfcbf278a) : ℤ),
    w1 :=
      (((0x7dcdad906c44a06e * radix256 +
           0x74bbf01eb40e51b7b7ca6296e755bffdc95775761cd9ab4b230da736f5699bec) * radix256 +
         0xc7c4e713482c3c572b9e1fd63059b3875e49642df9d0a1d02d7bdb8187a3d983) : ℤ),
    w2 :=
      (((0xb84c7728b29cf684 * radix256 +
           0xa26278b44a903b1dda0b184f4c4312f3c287635ed579defc16789b85fc021bcc) * radix256 +
         0xe028363bc27d5823583269e14082b4b9e47545d91260ed9e3dae4de4e88d10a7) : ℤ),
    w3 :=
      (((0xded41b16e9d92818 * radix256 +
           0x2e0e974cb8e938eedeacae4320c6237fae2466c0d4b7af59d0d4ea2497ed543e) * radix256 +
         0x7a79fdde2cb5f49443bacb0a0887174e0549217956272918c9b1863a7acd8af1) : ℤ),
    w4 :=
      (((0x4f5f853dd3c31f26 * radix256 +
           0x1768c5d694a3c9e53f617596a10070b68d17e663300a27f9f6af9c37c4d97f17) * radix256 +
         0xb5dd07de7f039c501bf390225921a60fa527cc9defd18219788df6dc0d25fbf9) : ℤ),
    q :=
      -(((0x2e6e285298818148 * radix256 +
            0x5d532a481f6a87d27868ed0046554f473c3f8f12eccf83512c5e0aff30901cd5) * radix256 +
          0x11e7df34c928a0070faa8fb3d7380d77bc54776dfd2dd619789eee91d2a815c4) : ℤ),
    nUb := (0xa0d31f633b212b0573ac3c860ecca36176d : ℤ) },
  { k := 462, b := 720, Q := 738, N := 1,
    uLo :=
      0xfffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100000 * radix256 +
        0x3,
    w0 :=
      -(((0xb126b369880172 * radix256 +
            0x45bbf49d87a3b32a3273d7450f60a4a5edaae229f60ae3989b84d8512cef9691) * radix256 +
          0xb0b65ade9d707fbf4f84046a57f462868845ab67247703886850bfc74a1af46b) : ℤ),
    w1 :=
      -(((0x118c72902916c5b * radix256 +
            0x49c58b8616e21a83fd32a10f6c99936d7052bd9d45a055b8bb7ff97e4e7b6fab) * radix256 +
          0xcbde7caa3f4f6856c5630241f456fe42834e85bd097124352d95b3308bab3f75) : ℤ),
    w2 :=
      -(((0x19b5510fe21eeee * radix256 +
            0x27598e0c167374b3aac690c034ad78df2faddd0ff36358bac5417d054303326a) * radix256 +
          0x210acf1b48e188526b11051ea27837c8346a81619f44c3b21f9b53aa3dfd380e) : ℤ),
    w3 :=
      -(((0x1f15383607e90a1 * radix256 +
            0x208e0d216779cf5e7c369e71be290397b62003bca78b4f307a162507fca73f79) * radix256 +
          0x8608146c25057e6cceb20cedf1f7ac0b2f8a0be9d182cd0143cb2a5215a30b2f) : ℤ),
    w4 :=
      -(((0xb126b369880172 * radix256 +
            0x45bbf49d87a3b32a3273d7450f60a4a5edaae229f60ae3989b84d8512cef9691) * radix256 +
          0xb0b65ade9d707fbf4f84046a57f462868845a967fe00a567f8c53a50b7d79bc3) : ℤ),
    q :=
      (((0x67a07599096ae9 * radix256 +
           0x40996e88f3e6759cabec9ca5d38eec782a7db734f9572201ffb212d218bd91a) * radix256 +
         0x1b2821cba1dee89775defdd79c629bbbfb0c70249f83ce3fb974ed508c7d2607) : ℤ),
    nUb := (0xa3485d192f2a04758856287d953aa225edc : ℤ) },
  { k := 463, b := 720, Q := 738, N := 1,
    uLo :=
      0x7ffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x80000 * radix256 +
        0x3,
    w0 :=
      (((0x474e949095488b45 * radix256 +
           0xacccb6dd62dad79a039b15d4bcacbb14fa42a05edda709fc4821f733055626d1) * radix256 +
         0x8a16a043e1ba296a35a9621be87f580eab8dc36669d8719eaf91b8284cf9b250) : ℤ),
    w1 :=
      (((0x7104d3464a574b39 * radix256 +
           0x23e32ede6e9b703eacdfadba9307af8ded5ce1dcb57df33fd274e71b20067f3c) * radix256 +
         0x5dde959342d6e518f35ae5a243fc8f67dec91c989493f6328366383c7724fc1d) : ℤ),
    w2 :=
      (((0xa591d2aba04a8dd9 * radix256 +
           0xc24e62fc5d4e229bff9ca6216f6561ca753005e47a162abefcac41a11ed2dad7) * radix256 +
         0x2c10023b30b14d532b1a9c2d60074f00126e3ccedac98fd8897036f982be38bd) : ℤ),
    w3 :=
      (((0xc82f160058b82420 * radix256 +
           0x7f361a0889b9fb662fca1aca68deddb61a0c7b71e6da6d4caf76306b62d7d0ea) * radix256 +
         0x68c04a286cd7bc812b59f47ef7ec7b5654a36254b7582aaaf5ac368727c1dba1) : ℤ),
    w4 :=
      (((0x474e949095488b45 * radix256 +
           0xacccb6dd62dad79a039b15d4bcacbb14fa42a05edda709fc4821f733055626d1) * radix256 +
         0x8a16a043e1ba296a35a9621be87f580eab8d5c869ef6080c16e2cb024aa05157) : ℤ),
    q :=
      -(((0x29b63eb5b50ebff3 * radix256 +
            0x771678010bc098a4a94497e5d65af478f31a417dd7d6e9438a52efe81ab0586a) * radix256 +
          0xd3c7f54f611cbbaebdb183865b7d375933f477e7eb7d7e5fe945e9246456748a) : ℤ),
    nUb := (0xa5c5d478ba9e017fe3ead6decf99eb95d5b : ℤ) },
  { k := 464, b := 720, Q := 738, N := 1,
    uLo :=
      0x3ffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x40000 * radix256 +
        0x3,
    w0 :=
      (((0xb126b369880172 * radix256 +
           0x45bbf49d87a3b32a3273d7450f60a4a5edaae229f60ae3989b84d8512cef9691) * radix256 +
         0xb0b65ade9d707fbf4f84046a57f462868845ab67247703886850bfc74a1af46b) : ℤ),
    w1 :=
      (((0x118c72902916c5b * radix256 +
           0x49c58b8616e21a83fd32a10f6c99936d7052bd9d45a055b8bb7ff97e4e7b6fab) * radix256 +
         0xcbde7caa3f4f6856c5630241f456fe42834e85bd097124352d95b3308bab3f75) : ℤ),
    w2 :=
      (((0x19b5510fe21eeee * radix256 +
           0x27598e0c167374b3aac690c034ad78df2faddd0ff36358bac5417d054303326a) * radix256 +
         0x210acf1b48e188526b11051ea27837c8346a81619f44c3b21f9b53aa3dfd380e) : ℤ),
    w3 :=
      (((0x1f15383607e90a1 * radix256 +
           0x208e0d216779cf5e7c369e71be290397b62003bca78b4f307a162507fca73f79) * radix256 +
         0x8608146c25057e6cceb20cedf1f7ac0b2f8a0be9d182cd0143cb2a5215a30b2f) : ℤ),
    w4 :=
      (((0xb126b369880172 * radix256 +
           0x45bbf49d87a3b32a3273d7450f60a4a5edaae229f60ae3989b84d8512cef9691) * radix256 +
         0xb0b65ade9d707fbf4f84046a57f462868845aae75ad96c004c6dde69a58a1e41) : ℤ),
    q :=
      -(((0x67a07599096ae9 * radix256 +
            0x40996e88f3e6759cabec9ca5d38eec782a7db734f9572201ffb212d218bd91a) * radix256 +
          0x1b2821cba1dee89775defdd79c629bbbfb09c0c926d7bb21ba16b49e5d6d2e1d) : ℤ),
    nUb := (0xa84b9c6506c4cf5624756c4ee239a800000 : ℤ) },
  { k := 465, b := 720, Q := 738, N := 1,
    uLo :=
      0x1ffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20000 * radix256 +
        0x3,
    w0 :=
      (((0xe1274462500c8e * radix256 +
           0xa538f365f7b8219b6486929fa83fd0a73796bcf7847276786c7e344c4bbb4366) * radix256 +
         0xe6544b37995dce423e8f6c8f32704323d5fbd499df5a2450a953dc0bd5ace599) : ℤ),
    w1 :=
      (((0x164dc13b3ce8e4b * radix256 +
           0x43202d245c50f8bef3275b5be9f5b4c707e1d0746fef502a2d71d622862d674d) * radix256 +
         0xb49c4d9990b6ecfcaa21c63f28d41ca08ae1211570dcc13ca36809ab2615ba14) : ℤ),
    w2 :=
      (((0x20aca3bd4317ccd * radix256 +
           0xf9ae09b032adcf2b4604f2d2904af7d57e4b51c48fa37f63561b251d65909a6f) * radix256 +
         0xc3bd5fdc8580b62b85d96c876a254333da294abb65ae54d8900a250d821ff6bf) : ℤ),
    w3 :=
      (((0x27815e159368ec5 * radix256 +
           0x4b22ce99a5ceb26e35017e13cd5fa312fbfed9b8db1b7394af165d116a8558f7) * radix256 +
         0x20a8bc166149a34cb260d547e9c90feade29a8694f0890eb61f15bcbb9a41211) : ℤ),
    w4 :=
      (((0xe1274462500c8e * radix256 +
           0xa538f365f7b8219b6486929fa83fd0a73796bcf7847276786c7e344c4bbb4366) * radix256 +
         0xe6544b37995dce423e8f6c8f32704323d5fbd448aa618310ba58ea3e950b3b3f) : ℤ),
    q :=
      -(((0x83b4cf517e81bc * radix256 +
            0x9de739be6498d7238ea0c8bc41b5e41fd04b137ceb7cd9b1c0f3a1d63a7223e6) * radix256 +
          0xce480261f7591eba6b9259aff663d97cb4e5df3f4d8609cd379bd9e81f40b478) : ℤ),
    nUb := (0xaad9cbf4137c8aad687734034323ffe3091 : ℤ) },
  { k := 466, b := 720, Q := 738, N := 1,
    uLo :=
      0xffff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10000 * radix256 +
        0x3,
    w0 :=
      (((0xfe9f88560cba7be * radix256 +
           0x32439773ec55274959ae74a03c3cbaaf09d081d80c5c7af3b0d07adfa74c26fc) * radix256 +
         0x5507e3ff6d8f9cdb4f5b90c500fa6b57ccd87a214b9ccb9bd83f83766045fafb) : ℤ),
    w1 :=
      (((0x19391746c4286753 * radix256 +
           0xc4457fd85fbaedbd439873d500a09cec761d3a2799c0883e04ffb6f7db2dc149) * radix256 +
         0xbcad759e10a331eced46797c11c5955e1ecb003d3abba7b179ad3fcbe954c12f) : ℤ),
    w2 :=
      (((0x24f3779bfbf1790e * radix256 +
           0x8c07555f56a7688712de0b5769e600c8dafcfb094af7144b8d94c1c83658e453) * radix256 +
         0x88a87d5830378347aa4046c4ec1cd80e56ff3052828511f91eaf5fb8ab84e4ff) : ℤ),
    w3 :=
      (((0x2cad14f9c3f14889 * radix256 +
           0x40791ec57498f17d5f901e65b306f77ba16a5b1e773cadfc9ed647c53fd3a620) * radix256 +
         0x22eda9e442831e477a7ef18ee972bec0a726954f7a34ac0ece72224cd7d7b7e8) : ℤ),
    w4 :=
      (((0xfe9f88560cba7be * radix256 +
           0x32439773ec55274959ae74a03c3cbaaf09d081d80c5c7af3b0d07adfa74c26fc) * radix256 +
         0x5507e3ff6d8f9cdb4f5b90c500fa6b57ccd877429bb1b274670e0f6891b84cb2) : ℤ),
    q :=
      -(((0x94f1ec1635cbf95 * radix256 +
            0x9201e8647365c673e9e9ff34c463e23d6c4cb84f8d640d4a542f3c1833e19a4d) * radix256 +
          0x67a5919ea31395119deae8b710cb2a0651f7b8c5e3ee15dafaaa4401fa561b16) : ℤ),
    nUb := (0xad707a6f0bbc40e430ca473a3537fe24be4 : ℤ) },
  { k := 467, b := 720, Q := 738, N := 1,
    uLo :=
      0x7fff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x8000 * radix256 +
        0x3,
    w0 :=
      -(((0x38871858c801f183 * radix256 +
            0x1f94fa7007680a7c052a75521f3b148addffa9471af4670a46beea9d273fc6ad) * radix256 +
          0xc70f8bef10f248af79efabc0b155310cf038707cb009e8e1dcc81d9f0df1b267) : ℤ),
    w1 :=
      -(((0x599824a13d2a585e * radix256 +
            0x31ab62602bbdeb5ab5274a8998ff52ef6bc45bb0675f41337e036d447a50a4bd) * radix256 +
          0xf36d8f750e2b0f606f193ecfc178af2b0dc2a552b4aad4df25baa7cfd03f413d) : ℤ),
    w2 :=
      -(((0x8340d7a02545cff8 * radix256 +
            0xef0cf938480e6cfa998c6c542acd0ea2c8c8b9d8da8546343e6c3df88902882d) * radix256 +
          0xc91fde88e81ae3d811e61dc8d6d40b232fe5151583e4434586ccb3bc5724ece1) : ℤ),
    w3 :=
      -(((0x9eb1800491da7c31 * radix256 +
            0x6ffe1f784ede788d850807d2c7d164b61d3606ca2948d5d9f1fe13653582022a) * radix256 +
          0xeb77f5b836311c35c5686e177ab5862e46e6af64d6dc3aef19c5a02482b1f389) : ℤ),
    w4 :=
      -(((0x38871858c801f183 * radix256 +
            0x1f94fa7007680a7c052a75521f3b148addffa9471af4670a46beea9d273fc6ad) * radix256 +
          0xc70f8bef10f248af79efabc0b155310cf0386b63da0120f86fa093d9502dfa52) : ℤ),
    q :=
      (((0x21110c48752866db * radix256 +
           0x121667f02455e0deaffcd53779c43e648dc4b2694c6ada29374482a75310de10) * radix256 +
         0x2c5e0385fd38c6b0f529930f10237e1e1d93753fd8911daebeb69c71de385a49) : ℤ),
    nUb := (0xb00fbf529a73e53346738d53382d7b712c7 : ℤ) },
  { k := 468, b := 720, Q := 738, N := 1,
    uLo :=
      0x3fff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x4000 * radix256 +
        0x3,
    w0 :=
      (((0x7a4aafd63889467 * radix256 +
           0x8db8a90a99584c8db3ce6d5b399307d03a278aaacbd4e6956f0570d1c99bf2dc) * radix256 +
         0x17328c9427dd86bdc987c8003f4a14349364fbb03c99024330a1f4738af46c28) : ℤ),
    w1 :=
      (((0xc1d3ecb910e6318 * radix256 +
           0x23fc2d66e22ee28cb3044d8ed01b02c571f38c8ec8df2ca00fae06d76bc188b5) * radix256 +
         0x7bef5bf8cbd183be0d5772dee19903398f4484f9d8ae97e403e5ce51cfe4c47f) : ℤ),
    w2 :=
      (((0x11bf3e0335f5912a * radix256 +
           0x7fe5a6babf8bb8c37ddfbb99d663a06396f52bc7e061da66efda3af834d9f287) * radix256 +
         0x8900a0447f4de7ab090aea86dabfcaa39201fa0f0840dbaaca00810eafe7a5c1) : ℤ),
    w3 :=
      (((0x15750fb40c0038d5 * radix256 +
           0x7abb203988db546503f6543e248e19b569d4346fae5d9ce1ead21a4b2feedb92) * radix256 +
         0x468e22a577352cb76bdfca24b4b0bff2d82e6e30905f796edaa300fb61841b0e) : ℤ),
    w4 :=
      (((0x7a4aafd63889467 * radix256 +
           0x8db8a90a99584c8db3ce6d5b399307d03a278aaacbd4e6956f0570d1c99bf2dc) * radix256 +
         0x17328c9427dd86bdc987c8003f4a14349364fb580598c48dd19ce79b4758b7f8) : ℤ),
    q :=
      -(((0x47893ce2d85ceb0 * radix256 +
            0x9643845c48d695feff35e0339687faf537cc01e3fd0a460aa0a89605a22595d9) * radix256 +
          0x64bccf64a3f3fd0043cfaadea24eef04fbe029c052db2a8b55738c96952a70fc) : ℤ),
    nUb := (0xb2b7b24f3fc9ed791d3a1cfef1e6e353a00 : ℤ) },
  { k := 469, b := 720, Q := 738, N := 1,
    uLo :=
      0x1fff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x2000 * radix256 +
        0x3,
    w0 :=
      (((0x7364b49100aa1843 * radix256 +
           0x31690759f965714af93dae08f979bf5a9098d1f3c5be3e646a27375e5d376614) * radix256 +
         0xc13c11de17ab037d78693f2ab3e1365d363dd062dcac6113cfc7b1872ec591c0) : ℤ),
    w1 :=
      (((0xb6e4e9033014f6aa * radix256 +
           0x17ac5114c871ffeaa43d98c838234abfe3935cba76b23f45173a4b82a9e6abbc) * radix256 +
         0xc0975308b25352e0ca96f5fc63d00321ceb64e9cdd2edbacfde3b677dc7354e0) : ℤ),
    w2 :=
      (((0x10bef64c74cd6a809 * radix256 +
           0xbd04ba7591a3f27b10d2d52a58acca8f56dd43048ff2862963ca6e3f3faaccb7) * radix256 +
         0xfdb3716427cba72b7eaf58e75b8390b34728fc0eb722f5d99254ab64e67511c3) : ℤ),
    w3 :=
      (((0x143f33e998c68634c * radix256 +
           0x70aff4807553feea7b0b312b43bb2ca4ff3dc99977bdae73ab3f1f7e91960f96) * radix256 +
         0x244ba1c536b63abd82f5c0d652c371fcdeaab4c52bc68e60ea3ec013839e399) : ℤ),
    w4 :=
      (((0x7364b49100aa1843 * radix256 +
           0x31690759f965714af93dae08f979bf5a9098d1f3c5be3e646a27375e5d376614) * radix256 +
         0xc13c11de17ab037d78693f2ab3e1365d363dcdc8f3c1c93b9fa5f0d780d7f493) : ℤ),
    q :=
      -(((0x438034722f6ade66 * radix256 +
            0xe64349bacf0c8e9faaffeabf3ea98b6552fa8ac6b0f400e0ad1314244caf45a7) * radix256 +
          0xff5b412a9aa84f63522db6d1afeeccc4987d3c1fec27475b964defdb117ef27d) : ℤ),
    nUb := (0xb5686b49a6b6ca2f2bda06fe1574a39be2a : ℤ) },
  { k := 470, b := 720, Q := 738, N := 1,
    uLo :=
      0xfff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000 * radix256 +
        0x3,
    w0 :=
      (((0x1d907c5f8c374009 * radix256 +
           0x33d65246d1aac6a2e9eea816b1785b6b00b48264a830b83dbe1910d0a8fddd6e) * radix256 +
         0x624ec70a06e06bf5c11fac261f9bce7eb329c8da6ef16bd63689ab5256a92787) : ℤ),
    w1 :=
      (((0x2edbc427cf5f67a5 * radix256 +
           0xb1dfbb803560adb399a44a2f3e185e3703b328a0385114e0658da4d093373bee) * radix256 +
         0x2d01a44e11f0a62fa5a5283512091196ac17d3eaf1b845bbf4c70f8b953d4960) : ℤ),
    w2 :=
      (((0x44a57ada276d9772 * radix256 +
           0xcfad84f64dba187b8a2a025bda2617fdd852ea2e1f83f7be3a8b6468811ac963) * radix256 +
         0xb7dfc9d492b3fbef88516c52923fd586b00132660d247b56e1df30f58ef6323) : ℤ),
    w3 :=
      (((0x52ff6d0b6daee10a * radix256 +
           0xf4b354ae746f91cf91b181d41c5c44b4da95d50ac4474a039a69e8691bd37456) * radix256 +
         0x19226ed9d9b19c68a538f3fa052d1580110f6a62025b2d2fb35c9429cac54761) : ℤ),
    w4 :=
      (((0x1d907c5f8c374009 * radix256 +
           0x33d65246d1aac6a2e9eea816b1785b6b00b48264a830b83dbe1910d0a8fddd6e) * radix256 +
         0x624ec70a06e06bf5c11fac261f9bce7eb329c88520e8ba7788ba6b69f40105c2) : ℤ),
    q :=
      -(((0x114b47c84328279c * radix256 +
            0x7e09693963b5e710afb5a2188ca002cc02fea63b90205ca2a77493ffea395e7f) * radix256 +
          0xcab2dd440b103a39e4857c0ef26d4317f8eea6e6bb52dfdbedd923c023b9d2bb) : ℤ),
    nUb := (0xc005f0c7836638fa6c39ee51ae3e3ad6800 : ℤ) },
  { k := 471, b := 720, Q := 738, N := 1,
    uLo :=
      0x7ff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800 * radix256 +
        0x3,
    w0 :=
      -(((0x35e7fbe8087b94e * radix256 +
            0x4da0d15d003d0bd7ca5538bafb185469758ca56d8acbb2a4efe2ce6ff3b9ded8) * radix256 +
          0x3eccde944fca910d487fd263656b0705abadb3bd9862594ef449bfce92518cfa) : ℤ),
    w1 :=
      -(((0x55707508c8b6273 * radix256 +
            0xc30260882e0f8f3fa5a058318ba2d778f1693c7dd15a8872827c27c0cb83c531) * radix256 +
          0xda1575cb41d18827de31c25faf86e796c3e280405ec0b6f7e1b2741ca1ee5686) : ℤ),
    w2 :=
      -(((0x7d2a92118ae2bb5 * radix256 +
            0x50d77aa6e37af394d918d4431bb319922a1dd9d491837d289ebd1ab1d3d4b746) * radix256 +
          0x92c8b7aa6d9c084f289847f89792bc8e33d2a38c968699a979c496820428b2ff) : ℤ),
    w3 :=
      -(((0x975573f9f54d60b * radix256 +
            0x4dd014fd28db4d7b97d6436fc4b0f062ef22171f0021d07b7ccbc85de62b39c3) * radix256 +
          0x23652bd4ca7c042873780cfdd0650d17a967fe1a7384ae92788ddf6b8c7621fb) : ℤ),
    w4 :=
      -(((0x35e7fbe8087b94e * radix256 +
            0x4da0d15d003d0bd7ca5538bafb185469758ca56d8acbb2a4efe2ce6ff3b9ded8) * radix256 +
          0x3eccde944fca910d487fd263656b0705abadb3b8bc0fa7279b33b766e44743e3) : ℤ),
    q :=
      (((0x1f887920c03a925 * radix256 +
           0x75618f2b2dd28367db4b1f76908a830f7bdc9710468ed5cd92995950d7c9e659) * radix256 +
         0x9b489736f206f71a95b1effc4a1be0911834d568cb18845cafbec21d591beda7) : ℤ),
    nUb := (0xc2e6c519a42bce2b6d50331e7f8a7b6fa90 : ℤ) },
  { k := 472, b := 720, Q := 738, N := 1,
    uLo :=
      0x3ff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x400 * radix256 +
        0x3,
    w0 :=
      -(((0x3c08c0ee5a7c7cf4 * radix256 +
            0x239544a4d79be0020e7876915e824346b00bab0b4ec2b120a28c3bc8d2f9d57f) * radix256 +
          0x59ebc7444079f00616b94035d11024a57d12046c396c4f9b77beec04bb8d1ea3) : ℤ),
    w1 :=
      -(((0x5f26e5f04484dd97 * radix256 +
            0xc47bbd0b405cbb87771b1304112d478a83f3b0c4e2435e6a8fc2c41e0cec7f5a) * radix256 +
          0x254d44df2a8a1e66cdce17ccb1f61bb2c62cc11bd1a6a9f37ec594dfeeae6b43) : ℤ),
    w2 :=
      -(((0x8b65240ef3307d8a * radix256 +
            0xf7b2ca34d8076c7691bd891b8601277c31fe584048a5c1d90b68f0c77e04aace) * radix256 +
          0x5e9722699ae4ac901dcf3035719d77bb40ac743c8e5d75e457282d8be67ac4e2) : ℤ),
    w3 :=
      -(((0xa8898bd1b5ef7183 * radix256 +
            0xbe3b0ab6c34ff5e6005c7f81bbed687154830f14296fbc069f5bb39b14e9a2bd) * radix256 +
          0x7c1667763fff9dc9b21ecac44f776cf59a7d73416e3d04be45aec65061b499d) : ℤ),
    w4 :=
      -(((0x3c08c0ee5a7c7cf4 * radix256 +
            0x239544a4d79be0020e7876915e824346b00bab0b4ec2b120a28c3bc8d2f9d57f) * radix256 +
          0x59ebc7444079f00616b94035d11024a57d120440eb35f474af96d7286ab6c380) : ℤ),
    q :=
      (((0x231e2501ea0860a3 * radix256 +
           0xa0e6786668c0db8568a29c72b2ab0443d3e805b99380ad49ed36885539f2a9da) * radix256 +
         0xcb617d9aea102e60b714d796e0e5f70d491b0c22c09e3fd3e88f990e2c652b2c) : ℤ),
    nUb := (0xc5d10bb23acfeb9f87e7a748f51fa000000 : ℤ) },
  { k := 473, b := 720, Q := 738, N := 1,
    uLo :=
      0x1ff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x200 * radix256 +
        0x3,
    w0 :=
      (((0xce84af9ae10d50a * radix256 +
           0x43fc9d409e3bdd7fb09421ab5eae4510421825437880a1802e53604b9943367c) * radix256 +
         0x7637d3e5d6c0f733373e2d1f25276fd09cdb3f3d1f5a8d74eea94575e9077d7) : ℤ),
    w1 :=
      (((0x14752e27bfabcd76 * radix256 +
           0x82e818ff363f2cde5552711d1dfb2438b8b8f0b6d617d5109443a194fe5bb736) * radix256 +
         0xea0cef2dc1ea8fd186fc47fa56c4cf354e3479cce2c70f46e9d4e49f8b537e77) : ℤ),
    w2 :=
      (((0x1df85498a17b664f * radix256 +
           0x7651c6268c3fa216a79390becca6487c40aa30c96d0f6c926a3ea4536771c625) * radix256 +
         0xaa5a16693772b9b2b2e4fac50218fc09823e9c55f374912b288079712ca1b466) : ℤ),
    w3 :=
      (((0x243c52a6e356d2eb * radix256 +
           0x53e2f35e07bbef038455a466974f9b4aa57c6de302be023d820171b9b5cffb71) * radix256 +
         0x8504c3443fb9eddf9df21c48710e8b565a42c07496a428a1d8e1183e9e8d6814) : ℤ),
    w4 :=
      (((0xce84af9ae10d50a * radix256 +
           0x43fc9d409e3bdd7fb09421ab5eae4510421825437880a1802e53604b9943367c) * radix256 +
         0x7637d3e5d6c0f733373e2d1f25276fd09cdb3ef2a30186849f3e6af59119b0e) : ℤ),
    q :=
      -(((0x78ce32e119af86c * radix256 +
            0x3eeb7bbe98034f5ea4be4f71bf4cdf2876a0cb735d97339065f04149651880ba) * radix256 +
          0xe2a971ef647e805e53886528647258384466ce68300c47e2107196879cab9d81) : ℤ),
    nUb := (0xc8c4de592ebefdea86a5e9ba59f810a9870 : ℤ) },
  { k := 474, b := 720, Q := 738, N := 1,
    uLo :=
      0xff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x100 * radix256 +
        0x3,
    w0 :=
      -(((0x8c17dbdf0714ba49 * radix256 +
            0xec76d2e228232d344b0b3a1aa03b5e875af7778ac7f9af874f452c3c35dedec9) * radix256 +
          0xde3bd5ce4d7e127653a1c961634190ba8cc54c9cf57cb2bdfc10c8397c2b4e31) : ℤ),
    w1 :=
      -(((0xde0adf16e4ee8060 * radix256 +
            0xc0ccb3c434ba0fcad233fba7cfe163d6631d441baa906ffc8b3e4ad76ddbcde7) * radix256 +
          0x3aa9f7419f37fe675f2341d401bd87909ee2f3751c6261293043deafda0913bf) : ℤ),
    w2 :=
      -(((0x145494d2f7a3985e5 * radix256 +
            0x940308ef2c638e6784a32acfafadd7a069ac06cad489a3c6870d28a75bfb8c3e) * radix256 +
          0xb582553caf7784743c14e9265a1debb9c90fb07f35fd152cdbc29fafe69034a6) : ℤ),
    w3 :=
      -(((0x1894a94aa96604e6b * radix256 +
            0x5fbbd66ddb00947d40f2fc32a57ea263d99f1a26b28d28545f90a3594770c580) * radix256 +
          0xa7e15c0c04964352a899e7070cfc3fccc6843012352f4bb78b85478c0b3c6752) : ℤ),
    w4 :=
      -(((0x8c17dbdf0714ba49 * radix256 +
            0xec76d2e228232d344b0b3a1aa03b5e875af7778ac7f9af874f452c3c35dedec9) * radix256 +
          0xde3bd5ce4d7e127653a1c961634190ba8cc54c83b1e922a1b697ce088edd7534) : ℤ),
    q :=
      (((0x51f30337ddd9c616 * radix256 +
           0xd455e0e20c96e2968728c18d2fa6054f0825cc90e296c0753bf91e9b37fcef1d) * radix256 +
         0x5c6e217351b9ebf10b8178729e7bf6d6121dd564531b87d734180d4640f68fb2) : ℤ),
    nUb := (0xcbc2570e92a1c68ee57718cc661a0a35800 : ℤ) },
  { k := 475, b := 725, Q := 743, N := 1,
    uLo :=
      0xfff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x1000 * radix256 +
        0x3,
    w0 :=
      -(((0x17429c599e0dffc81 * radix256 +
            0x39114e806ea952bc8b680438b26cc0f9bf3191ef5e2c3754d085a2550cf6b335) * radix256 +
          0x2c155e7f526177428aad9e3b8f42306c7f0f038fd78e9c1fac0ab649e47594a7) : ℤ),
    w1 :=
      -(((0x24ddd5b112da67762 * radix256 +
            0xc5a5323b43ab45c59bf804594f314953854e441f2948db4768c9c57d5a6a3fc0) * radix256 +
          0xabff6eecc769babcbda8aa5072465e54d7a037c3a925e6df8cd5bf66d573c382) : ℤ),
    w2 :=
      -(((0x36022d8fe6e751faa * radix256 +
            0xed6b32428cbd2697d08e0b944cd410db4d7145a0b07a5366aea806cf1a6bbbc4) * radix256 +
          0x25545e6a68f9fdd8f4d7c0682e644fae4b0388cc7f1a256ffad11081b5e2306c) : ℤ),
    w3 :=
      -(((0x414cb4adc9318380c * radix256 +
            0xfe580f2359d93bb93b42889da10267da30a7efed3d985253517bfbe2b4c57d2b) * radix256 +
          0x2f5284ea9c10c2068eb3a443a1b06170b30427bd9ebbb0c88f078eb77a24e43d) : ℤ),
    w4 :=
      -(((0x17429c599e0dffc81 * radix256 +
            0x39114e806ea952bc8b680438b26cc0f9bf3191ef5e2c3754d085a2550cf6b335) * radix256 +
          0x2c155e7f526177428aad9e3b8f42306c7f0f036e48dea36d4e62c85edb43754e) : ℤ),
    q :=
      (((0xd9b395774cc67ae1 * radix256 +
           0x8c93e3bad501f309109000209cc48859c61cb22fcb1ca3f2984423284d738c8b) * radix256 +
         0x7fea106d7508437a32fb0c14e3042de8589172294529cebe222efbbd40deba84) : ℤ),
    nUb := (0xcec9900afff39daad09a9994b2e697289d0 : ℤ) },
  { k := 476, b := 725, Q := 743, N := 1,
    uLo :=
      0x7ff * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x800 * radix256 +
        0x3,
    w0 :=
      -(((0x1b0939613de57f230 * radix256 +
            0x22b49cc3207aaabf82bc34a09f46ee573cebee50494b2ef16f25959cef24c853) * radix256 +
          0x2b6832a26264682503229fce644b17792d99305190e4a3ccf8de7e8a21e0326a) : ℤ),
    w1 :=
      -(((0x2ad9e176ef54d87cd * radix256 +
            0xb9094ee4a5aa4eab567dcb7cd8a49274c8ec6dc378c906e3cb095b2025f64cb3) * radix256 +
          0x2324468af689fa9c0b9e079e0c3b2bcfda5cefcf539920de911a3c5df19e407b) : ℤ),
    w2 :=
      -(((0x3ec695b4422a66a4b * radix256 +
            0x71bab5888de3bf4869ae74037274455ef0390fb8ac47ce70829364f7e9476881) * radix256 +
          0xac540b7f6ae20b6c0f07eea2e5a64e86e982e1a00638003a6361dc30810485cc) : ℤ),
    w3 :=
      -(((0x4be65528f518895f2 * radix256 +
            0xb055bd8218175055c7d6da0869e225bc32035edec3b41b6c9617e92b652630f7) * radix256 +
          0x3a35f9167f5154c1749685a57dc84e872cdc3f23f59a66d6c3512c8c7cc55e8) : ℤ),
    w4 :=
      -(((0x1b0939613de57f230 * radix256 +
            0x22b49cc3207aaabf82bc34a09f46ee573cebee50494b2ef16f25959cef24c853) * radix256 +
          0x2b6832a26264682503229fce644b17792d99303e1049064f7b5f0091a291925b) : ℤ),
    q :=
      (((0xfd0a815b16f5959d * radix256 +
           0x9654b221852fa3ebd3c196dc395da41d8c007f732f7dd7f25be3c58336d1845f) * radix256 +
         0xf7bc13e894259277087b67cfa7f01456acc3e39362a2384221cb27475ce2df27) : ℤ),
    nUb := (0xd1daa3bff2fc0ccbebf7a8abfd5f5240000 : ℤ) },
  { k := 477, b := 720, Q := 738, N := 1,
    uLo :=
      0x1f * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x20 * radix256 +
        0x3,
    w0 :=
      (((0x358668d361d8b694 * radix256 +
           0x420731a218fe18f710382cc15ceb2a8afa58f0ab4c064da01fd2e86ddfd0242e) * radix256 +
         0xcaa770d405e4e8ec4b2d9866344bb935cca6b2d7948618ec284651fc6375db72) : ℤ),
    w1 :=
      (((0x54d5ce20ce8fade0 * radix256 +
           0x6a4ec8c14e890a9e2e06714b1651122625ac3676dfb48d2f0d19bc77d2494f57) * radix256 +
         0x3fc166017a6c21cae8f40be82c10e5b39a5cf093097cf20e0046c45f7efa1e5e) : ℤ),
    w2 :=
      (((0x7c48027078815792 * radix256 +
           0xf8fccc3a5e34e7fea0a4b52d3fe03ab8c0defa17fbaab99368940258eb28c8fc) * radix256 +
         0x1c25105e8ccc0688c1c05b6f0be5908105b40b0c14049ea52b323b07b81dec17) : ℤ),
    w3 :=
      (((0x964386d4d2983266 * radix256 +
           0xd09cf6ba1841220a028f4ccdf357a474f63f38ad51fdc9ea9bb6af30f0a025e7) * radix256 +
         0x4dd3fa2cb50112302230ad6d6e991b0f3e1e6705627fcca7d4f1abf52c1af1e) : ℤ),
    w4 :=
      (((0x358668d361d8b694 * radix256 +
           0x420731a218fe18f710382cc15ceb2a8afa58f0ab4c064da01fd2e86ddfd0242e) * radix256 +
         0xcaa770d405e4e8ec4b2d9866344bb935cca6b2d65fa4812ad329e4fbda4d96b1) : ℤ),
    q :=
      -(((0x1f4f654d6cb6f74c * radix256 +
            0x2847971f358af1a71dce4489b965e79b2b5345cb93ae3f8eed46d409f2792b28) * radix256 +
          0x7519f52d748738de9dc67381f7c52c7dcdb63ff82c958f9a520a8e0c162e68c7) : ℤ),
    nUb := (0xd4f5acd8272bf8aef956cfedf4cad7b45b0 : ℤ) },
  { k := 478, b := 720, Q := 738, N := 1,
    uLo :=
      0xf * radix256 +
        0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe,
    uHi :=
      0x10 * radix256 +
        0x3,
    w0 :=
      (((0x19f8ca38f35bba29 * radix256 +
           0xa396bf1fb5b11cc773c81e271d2f1f40ecd341d4cfa3a5ae249ebd05d6586071) * radix256 +
         0xf7f9e397dd6cc913960ff3b3b15701da4518cb2f01465de7961078ecfba2d22e) : ℤ),
    w1 :=
      (((0x292a152cea3223b6 * radix256 +
           0x45f9792100b1117ffc0919e949c83639ade469c120861379b88257cbed3e58ea) * radix256 +
         0x62339f8ea79ba97954eec65274814695f8ddd2b085a3d249f04fe2010a38a3f2) : ℤ),
    w2 :=
      (((0x3c4e031b89c18b5c * radix256 +
           0xcbb1f00bd26e2536beb5e825a8e0538d393bba17fb1fb3b9bb3693195c5d39f6) * radix256 +
         0x70ba9d84b85bea5f600110405e73d722a286d3ee479fae1035b7f86b6c0c46f3) : ℤ),
    w3 :=
      (((0x48e9835d2337846b * radix256 +
           0x4b1a1827804d57bfda7b3a5a9d373ec0c9ce5f9c8185cd2ff821b6d1f19dee53) * radix256 +
         0xc70ed392c8ff0898e85825d759df4a95c4430f5f2c501960fdd57577672aa4ea) : ℤ),
    w4 :=
      (((0x19f8ca38f35bba29 * radix256 +
           0xa396bf1fb5b11cc773c81e271d2f1f40ecd341d4cfa3a5ae249ebd05d6586071) * radix256 +
         0xf7f9e397dd6cc913960ff3b3b15701da4518cb2eb65603a88ff4ef6e9f73b6ae) : ℤ),
    q :=
      -(((0xf314af3f6d6698c * radix256 +
            0xa262ba014afff4b88840fbc22c9916f8c11127ec50e26dcb93e39ac616e5f878) * radix256 +
          0x6a39bbf6ca2ee065beded29ec32a44bbb3c5080cc24a78d208bf3788021d3fef) : ℤ),
    nUb := (0xd81ac637f3de8fb0741d5cae541fcaa0800 : ℤ) }
]

private lemma certs_449_478_ok :
    checkFiveDBatch 449 478 certs_449_478 = true := by
  decide +kernel

/-- For $449 \le k \le 478$, $n \ge k + 1$, $P(L_n^{(k)}) \le 7$, and
$n < 8.5 \cdot 10^{20} k^7 (\log k)^3$, we have $n \le 620$. -/
theorem smallK_449_to_478_le_620 {k n : ℕ} (hk_lo : 449 ≤ k) (hk_hi : k ≤ 478)
    (hn : k + 1 ≤ n) (hp : largestPrimeFactorNat (genLucasNat k n) ≤ 7)
    (hn_ub : (n : ℝ) < 8.5e20 * (k : ℝ) ^ 7 * Real.log k ^ 3) : n ≤ 620 :=
  smallK_range_le_620_of_batch 449 478 certs_449_478
    certs_449_478_ok hk_lo hk_hi hn hp hn_ub

end Papers.arxiv_2311_13047
