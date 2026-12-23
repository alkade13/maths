#!/bin/sh
# Regenerate formal/AndrewsCurtis/Certificates.lean from the JSON certificates.
cd "$(dirname "$0")/.." || exit 1
C=certificates
python3 code/lean_export.py formal/AndrewsCurtis/Certificates.lean \
  AK2_trivial=$C/AK2_trivialization.json \
  MS3_YxxY_equiv_AK3=$C/reproductions/MS3_YxxY_equiv_AK3.json \
  MS3_yxxy_equiv_AK3=$C/reproductions/MS3_yxxy_equiv_AK3.json \
  MS2_YxxY_equiv_AK2=$C/family_ms_ak/MS2_YxxY_equiv_AK2.json \
  MS3_family_equiv_AK3=$C/family_ms_ak/MS3_YxxY_equiv_AK3.json \
  MS4_YxxY_equiv_AK4=$C/family_ms_ak/MS4_YxxY_equiv_AK4.json \
  MS8_YxxY_equiv_AK8=$C/family_ms_ak/MS8_YxxY_equiv_AK8.json \
  MS3_yxyXYY_equiv_AK3=$C/family_msB/MS3_yxyXYY_equiv_AK3.json \
  MS4_yxyXYY_equiv_AK4=$C/family_msB/MS4_yxyXYY_equiv_AK4.json \
  MS2_yxxy_equiv_AK2=$C/new/MS2_yxxy_equiv_AK2.json \
  MS4_yxxy_equiv_AK4=$C/new/MS4_yxxy_equiv_AK4.json \
  MS3_XyxYYY_equiv_AK3=$C/family_F3/MS3_XyxY3_equiv_AK3.json
