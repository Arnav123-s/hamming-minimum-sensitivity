# SPDX-License-Identifier: Apache-2.0
"""Check the exact literature versions in a separate directory. No network use unless requested."""
import argparse
from pathlib import Path
from urllib.request import urlopen
import hashlib,re

# Separate short anchors for the journal correspondence. The file hash protects the full wording.
PAPERS={
 "2412.04461v2":(17,"9ca0c0d0461040ce6bb1bd97f86886eafb40f830455b1d1e077be0145f0319ed",{
    1:["Low-degreecoloringswithoutnon-essentialarguments","surjectivefunctionfromthevertexsetofagraphGontoafinitesetK",
       "theydifferinexactlyoneposition","2412.04461v2[math.CO]12Nov2026"],
    2:["saidtodependontheithargumentessentially","differinginonlytheithposition","f(¯x)̸=f(¯y)"],
    12:["{¯y∈N(¯x):f(¯y)̸=f(¯x)}","s(f)=max¯xs(f,¯x)","Theorem3.Fixanintegerq≥2",
        "minimumofs(f)overallcoloringsofH(n,q)withnessentialarguments",
        "q−12logqn−q−12logqlogqn−Oq(1)≤sq(n)≤q−12logqn+q−14logqlogqn+Oq(1)",
        "Theupperboundisattainedbya2-coloring."]}),
 "2005.00566v2":(21,"de2b8792e0bdda6266131ff20d18bf05e2224f5fb39a091301048365575f9f60",{
    1:["JakeWellens","Published23December2022"],
    12:["Conjecture3.17.","n(f)≲4s(f)","S(f)≲1"],
    17:["Wegener[25]","monotoneaddressfunction","Θ(4s(f)√s(f)"]}),
 "2412.16088v2":(9,"6578595ee1dc6bab85bf62179b645464b00348830e269f09156277bf50420ad7",{
    1:["2412.16088v2","20Feb2025","BooleanFunctionswithMinimalSpectralSensitivity"],
    5:["Theorem7(Implicitin[Sim83])","s0(f)+s1(f)≥logn−loglogn+2"],
    6:["Theorem9.","s0(f)=(c+o(1))logn,s1(f)=(1−c+o(1))logn"]})}

def require(ok,msg):
    if not ok: raise ValueError(msg)

def verify(data,key):
    from pypdf import PdfReader
    from io import BytesIO
    nr,digest,parts=PAPERS[key]
    require(hashlib.sha256(data).hexdigest()==digest,"PDF digest differs for "+key)
    reader=PdfReader(BytesIO(data))
    require(len(reader.pages)==nr,"unexpected page count")
    checks=0
    for num,marks in parts.items():
        printed="".join(reader.pages[num-1].extract_text().split())
        for token in marks:
            require(token in printed,f"check {key} page {num} item {checks+1}")
            checks+=1
    return checks

def verify_all(directory,fetch=False):
    total=0
    for key in PAPERS:
        p=directory/(key+".pdf")
        if fetch and not p.exists():
            p.parent.mkdir(parents=True,exist_ok=True)
            with urlopen("https://arxiv.org/pdf/"+key,timeout=120) as response:
                raw=response.read(16*1024*1024)
            verify(raw,key)
            with p.open("xb") as f: f.write(raw)
        data=p.read_bytes()
        total+=verify(data,key)
        try: verify(data[:-1]+bytes([data[-1]^1]),key)
        except ValueError as exc:
            if "digest differs" not in str(exc):raise
        else: raise ValueError("a corrupted reference passed")
    return (len(PAPERS),total,len(PAPERS))

if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--directory",type=Path,required=True)
    cli.add_argument("--fetch",action="store_true")
    args=cli.parse_args()
    print("papers, anchors, corruption rejections",verify_all(args.directory,args.fetch))
