def main():
    import hashlib,json,pathlib,platform,subprocess,sys
    artifact=pathlib.Path(__file__).resolve().parents[1]
    root=artifact.parents[3]
    private=root/'private_sources'
    private.mkdir(parents=True,exist_ok=True)
    pin='649ccd812871bba1c41e7a9783ac267d4bdce574'
    lls=private/('lls-grh-'+pin)
    if not lls.exists():
        archive=private/'lls-grh.tar.gz'
        subprocess.run(['curl','--fail','--location','--silent','--show-error','https://codeload.github.com/senamakel/lls-grh/tar.gz/'+pin,'-o',str(archive)],check=True)
        subprocess.run(['tar','-xzf',str(archive),'-C',str(private)],check=True)
    system,machine=platform.system(),platform.machine()
    if (system,machine)!=('Darwin','arm64'):
        raise RuntimeError('This exact bootstrap is for the recorded Darwin arm64 environment. Select and hash the official Lean 4.36.0 asset for your platform separately; do not substitute another Lean version.')
    name='lean-4.36.0-darwin_aarch64'
    digest='49acada8749ad1343eff1224a3d2510ac61ed53363d37b5e738e8c587e7deabd'
    if not (private/name/'bin/lean').exists():
        archive=private/(name+'.tar.zst')
        subprocess.run(['curl','--fail','--location','--silent','--show-error','https://github.com/leanprover/lean4/releases/download/v4.36.0/'+archive.name,'-o',str(archive)],check=True)
        actual=hashlib.sha256(archive.read_bytes()).hexdigest()
        if actual!=digest: raise RuntimeError('Lean release digest mismatch')
        subprocess.run(['tar','-xf',str(archive),'-C',str(private)],check=True)
    subprocess.run([sys.executable,str(artifact/'scripts/setup_build.py')],check=True)
    subprocess.run([sys.executable,str(artifact/'scripts/prepare_pilots.py')],check=True)
    print(json.dumps({'lls':str(lls),'lean':name,'archive_sha256':digest,'note':'Setup only; no theorem build or kernel verification implied'}))

if __name__=='__main__':
    main()
